import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s40922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 891803990382395424) (lf 57349)) (node (lf 125355869642884) (lf 112161729380396) (lf 125355869642884) (lf 125355869642884)) (node (lf 11806208974138999439392) (lf 1130494775464869902) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 7852564549) (lf 6493992579054663139336) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803497552822404) (lf 3408225) (lf 9002803831672416895012) (lf 900803497552822404)) (node (lf 91277957880799342247591950) (lf 109962840309806) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044949476249747592) (lf 101165472088096) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127393965) (lf 8707529812508821061644) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161191059) (lf 116558433779736) (lf 9076689893756261417008) (lf 14161191059)) (node (lf 101716973625493) (lf 9297978763947629002798) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319253) (lf 1130512369932877872) (lf 134704470319253) (lf 134704470319253)) (node (lf 13798700558169410289718) (lf 7305703364793423233038) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1677910037) (lf 139648446742556) (lf 9076897071433748742214) (lf 1677910037)) (node (lf 516147) (lf 1130485978969063432) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 17181573275) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 828744798566613014) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 140749299908640) (lf 4630585349)) (node (lf 126456052433063) (lf 100067638165556) (lf 126456052433063) (lf 126456052433063)) (node (lf 11953940565910847266820) (lf 1130538755930636302) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7986815079) (lf 8707655911099364409352) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217674763) (lf 3408241) (lf 1062963872275464228) (lf 42334217674763)) (node (lf 8781505959783715651726) (lf 112162400469046) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082885) (lf 135250333057056) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654017663206) (lf 7305703363693911605260) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 86321931657363) (lf 139648178307096) (lf 8707746009480191049784) (lf 86321931657363)) (node (lf 65424767508519) (lf 7822338320538517733428) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426781003847) (lf 1130512370469748792) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896633) (lf 9076861011850404134926) (lf 16577896633) (lf 16577896633))) (node (node (lf 3825410057) (lf 9297942725255005323292) (lf 1153055660595642472) (lf 3825410057)) (node (lf 1466523) (lf 138002669043720) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 1130537662861443182) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 6789149499130388987926) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 1044943972181000224) (lf 13221798021)) (node (lf 59926403964965) (lf 116561118134336) (lf 59926403964965) (lf 59926403964965)) (node (lf 127008023060679) (lf 138002669142036) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 9002893888271801679880) (lf 16577781959) (lf 16577781959))) (node (node (lf 918820095354028164) (lf 3375485) (lf 7305739406784581795878) (lf 918820095354028164)) (node (lf 11879694508) (lf 139652204838996) (lf 11879694508) (lf 11879694508)) (node (lf 8707854109071898132620) (lf 1044925283906158628) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577896691) (lf 8707908114877520871436) (lf 16577896691) (lf 16577896691))) (node (node (lf 6641530511650192507012) (lf 9297978751853001097240) (lf 9002902928456405270596) (lf 6641530511650192507012)) (node (lf 100617327796375) (lf 9298113876334496874550) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839167561) (lf 1130512371275055172) (lf 5839167561) (lf 5839167561)) (node (lf 1040507) (lf 7231862348601457147924) (lf 1040507) (lf 1040507))) (node (node (lf 1286173) (lf 7896071240443822080028) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 85221546655756) (lf 8389107741) (lf 8389107741)) (node (lf 1040479) (lf 8781280757807751200776) (lf 1040479) (lf 1040479)) (node (lf 3326217) (lf 9076626829067826954262) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3408207) (lf 1108016358136594464) (lf 10134610055)) (node (lf 130304007577741) (lf 139652204838996) (lf 130304007577741) (lf 130304007577741)) (node (lf 4899512329) (lf 1130512368188047382) (lf 4899512329) (lf 4899512329)) (node (lf 9224444023324234301610) (lf 9076861008551869251592) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2214715405) (lf 6346382606463792283672) (lf 936849889374437424) (lf 2214715405)) (node (lf 29140480991253) (lf 7379562415175108132908) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 138002669289510) (lf 1728595) (lf 1728595)) (node (lf 16443662517) (lf 747675606019473422) (lf 16443662517) (lf 16443662517))) (node (node (lf 118207768879251) (lf 9371900836136794882072) (lf 1044949476047650886) (lf 118207768879251)) (node (lf 1405158271937331224) (lf 7896161336625625464904) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 761931) (lf 1062958374113345606) (lf 761931) (lf 761931)) (node (lf 9445872513899808129212) (lf 1153022669609173012) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6509830173) (lf 1425454) (lf 6509830173) (lf 6509830173)) (node (lf 8523341879) (lf 1062934733606715404) (lf 8523341879) (lf 8523341879)) (node (lf 1594336947366314084) (lf 7231799291609604079624) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3326231) (lf 9076861016248450646038) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1161938600137375748) (lf 3457325) (lf 1071947978161569824) (lf 1161938600137375748)) (node (lf 30239724199943) (lf 138550008840236) (lf 30239724199943) (lf 30239724199943)) (node (lf 869299194305118384) (lf 882790748645785614) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443580645) (lf 1153011673687425032) (lf 16443580645) (lf 16443580645))) (node (node (lf 109961364447364) (lf 3539297) (lf 936849888569131044) (lf 109961364447364)) (node (lf 105015240155303) (lf 139649654702126) (lf 105015240155303) (lf 105015240155303)) (node (lf 614411) (lf 108862053597216) (lf 614411) (lf 614411)) (node (lf 1135037413930401964) (lf 1153003977374351372) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7748434236364146507923) (lf 139648178307096) (lf 1071971072335527984) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 9372080992216517935150) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653364932) (lf 1130531061630828592) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880247) (lf 7305739393590442262542) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301641) (lf 105563585773596) (lf 1071984268622545000) (lf 31337759301641)) (node (lf 417835) (lf 1130493675550572552) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 1130534363923857512) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067233) (lf 1044917583901622294) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 1044936275599491104) (lf 2483200005)) (node (lf 1400875) (lf 116560312827956) (lf 1400875) (lf 1400875)) (node (lf 112713432342661) (lf 85222083526676) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 7231952413996934955016) (lf 7449927751) (lf 7449927751))) (node (node (lf 5167620109) (lf 3195253) (lf 140751448342564) (lf 5167620109)) (node (lf 35737416622125) (lf 112163071557696) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886871693) (lf 17180876832) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654017630382) (lf 7231952416195958210572) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 117108525670547) (lf 7822194189957278826520) (lf 9002902921859335503928) (lf 117108525670547)) (node (lf 34638307581975) (lf 9298113875234985246772) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211661586583) (lf 1062950674377408539) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248985321) (lf 936831195797438484) (lf 17248985321) (lf 17248985321))) (node (node (lf 101715094446217) (lf 7527082315773431414812) (lf 1153055660864077932) (lf 101715094446217)) (node (lf 2056347) (lf 1130533257969762312) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 140754334629998) (lf 14832804045) (lf 14832804045)) (node (lf 3326211) (lf 9076545764274534137878) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 1107994367903711264) (lf 2617319431)) (node (lf 59926672416781) (lf 139650862661696) (lf 59926672416781) (lf 59926672416781)) (node (lf 117661167575174) (lf 1130533258775068692) (lf 117661167575174) (lf 117661167575174)) (node (lf 1621353597059760200) (lf 8560181037701221892104) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 918828892453707908) (lf 3473789) (lf 1153029267886997542) (lf 918828892453707908)) (node (lf 1466419) (lf 139653010145376) (lf 1466419) (lf 1466419)) (node (lf 5033746447) (lf 1071946881670430756) (lf 5033746447) (lf 5033746447)) (node (lf 16309182643) (lf 666610812324053006) (lf 16309182643) (lf 16309182643))) (node (node (lf 7822230220957683957892) (lf 7822284261949826400280) (lf 1062963874422947908) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 9298059838636526469184) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839069209) (lf 1130531062973005892) (lf 5839069209) (lf 5839069209)) (node (lf 2056435) (lf 7231871355800711905300) (lf 2056435) (lf 2056435))) (node (node (lf 85837127663781805736280076) (lf 7822320292945868685340) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980123837) (lf 792718755963994124) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 5534689829625983565832) (lf 1843297) (lf 1843297)) (node (lf 3408145) (lf 9076680872263355498518) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355901063) (lf 3178841) (lf 6494001601647080685604) (lf 13355901063)) (node (lf 6936768500368374268044) (lf 139654889193596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147973) (lf 1071941933532561430) (lf 128106595147973) (lf 128106595147973)) (node (lf 59930564993069) (lf 1153055654153191432) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 3288604687) (lf 7379400274593406222360) (lf 7305793455477668479024) (lf 3288604687)) (node (lf 64325255864341) (lf 9371810775139363586092) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 1071947981182058534) (lf 16309199059) (lf 16309199059)) (node (lf 16980549813) (lf 891790796242812942) (lf 16980549813) (lf 16980549813))) (node (node (lf 118209782145171) (lf 1277980) (lf 1107999870830952518) (lf 118209782145171)) (node (lf 12416639157) (lf 9298122900026426048596) (lf 12416639157) (lf 12416639157)) (node (lf 614427) (lf 1130537660177088582) (lf 614427) (lf 614427)) (node (lf 14093884496544902529086) (lf 8560181044298291658772) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 53330676293657) (lf 1638472) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114341567) (lf 1098963530625744908) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 9076473698983914684424) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 1153056754604359702) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 882802288551657504) (lf 1138823)) (node (lf 1324114368627269638) (lf 105564793733166) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1153027620231119024) (lf 114359612325902) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676933) (lf 8707610875103090622472) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3309923) (lf 9076680879959936892964) (lf 9597722763)) (node (lf 131404458762415) (lf 112162266251316) (lf 131404458762415) (lf 131404458762415)) (node (lf 128656552321162) (lf 127553751547936) (lf 128656552321162) (lf 128656552321162)) (node (lf 1040495) (lf 1107962482066194444) (lf 1040495) (lf 1040495))) (node (node (lf 46731190542357) (lf 100065759117336) (lf 8781695110963702595632) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 7527136372163099492404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 1130534360165761072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 8781532962685419290638) (lf 16577781975) (lf 16577781975))) (node (node (lf 31338296188949) (lf 117658213859356) (lf 1071986467645800556) (lf 31338296188949)) (node (lf 1548459) (lf 1130500272620437512) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 140754334580840) (lf 8389402717) (lf 8389402717)) (node (lf 17249050817) (lf 1107967979624333334) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 140749836845088) (lf 10000343173)) (node (lf 15772000427) (lf 105565330604086) (lf 15772000427) (lf 15772000427)) (node (lf 1026937276964864197) (lf 1130494775867523092) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6912794663) (lf 8781478916191355863048) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049483) (lf 3211639) (lf 9076861023945032040484) (lf 95118293049483)) (node (lf 4362477615) (lf 123158724870216) (lf 4362477615) (lf 4362477615)) (node (lf 121510062301325) (lf 1130500274499485732) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449944113) (lf 8560172032700990390284) (lf 7449944113) (lf 7449944113))) (node (node (lf 117108525703317) (lf 7379508360984463310872) (lf 140751448506424) (lf 117108525703317)) (node (lf 101717107957911) (lf 7379562420672666271798) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 1071957876786708536) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753999134952) (lf 882786895388737556) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 101165338640520) (lf 9371756723147742019612) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362575917) (lf 1130537656016338952) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 140754334679156) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 936845489583030294) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 130855843250208) (lf 4764852231)) (node (lf 90673421238059478307651596) (lf 139651399532616) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1646665) (lf 1130538756333289492) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 1153030365385375752) (lf 1925227) (lf 1925227))) (node (node (lf 3154239499) (lf 3383707) (lf 9002902911963730853926) (lf 3154239499)) (node (lf 16308936883) (lf 7084360466799689891884) (lf 16308936883) (lf 16308936883)) (node (lf 1504262754990112782) (lf 140754334023716) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 68727329169461) (lf 675618011578810382) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447000599) (lf 9371810764144247308312) (lf 8707908145663846449220) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 9371864829330008408128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054145634376) (lf 1130534361507938372) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 14020088513050675347516) (lf 7305703368091958116372) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 846763051944411276) (lf 9298077833243826683932) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 882790748511567884) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 936830095480487944) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3358995) (lf 9002902903167637831702) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1677795335) (lf 3342681) (lf 8560036937906308562980) (lf 1677795335)) (node (lf 8707709974640019669132) (lf 109962706092076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 140747891458070) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315497005) (lf 639588115048153100) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288604681) (lf 9371648634557661675544) (lf 8781532981377116962864) (lf 3288604681)) (node (lf 93091568025196665124454420) (lf 7822338316140471222316) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1089988771796639890) (lf 1130538757541249062) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104664461493) (lf 1071934784021987342) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963870386017198226) (lf 100066027552796) (lf 9003056051943247773766) (lf 963870386017198226)) (node (lf 106115288703129) (lf 96767426125872) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 127557308735592) (lf 1810635) (lf 1810635)) (node (lf 141304358953199) (lf 8707908119275567382548) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1315106069726666756) (lf 1835104) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1144019871287656622) (lf 140754333827084) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1876069) (lf 882780298318970888) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 882795691481792544) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1089541) (lf 3408183) (lf 1062946276330831904) (lf 1089541)) (node (lf 127005875364007) (lf 117659421818926) (lf 127005875364007) (lf 127005875364007)) (node (lf 55531042086981) (lf 1130533258372415502) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 7231916385199915925512) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 8707755005684329529380) (lf 7453250302387237781643)) (node (lf 131404458745999) (lf 138550545711156) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928551661581) (lf 130852286480416) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438324271) (lf 936838891842076684) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 83418980732527781374738436) (lf 116558433779736) (lf 1153052358302613552) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 9371810779537410097204) (lf 1499191) (lf 1499191)) (node (lf 6376054855) (lf 1130538758212337712) (lf 6376054855) (lf 6376054855)) (node (lf 140204310192311) (lf 1044949472289554446) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3825410069) (lf 7527046286976412385308) (lf 140753461969006) (lf 3825410069)) (node (lf 1564843) (lf 1130511267736879112) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 1108015261108060268) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 7305649325995941199894) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 1098986069003108384) (lf 11074117765)) (node (lf 1417261) (lf 138550679928886) (lf 1417261) (lf 1417261)) (node (lf 1026937276964839556) (lf 1130511268542185492) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638257831) (lf 936856483759947784) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093893) (lf 3342711) (lf 936845490656772134) (lf 112710479093893)) (node (lf 401453) (lf 138552156323916) (lf 401453) (lf 401453)) (node (lf 130305886822541) (lf 891802896575283236) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317522337840) (lf 8707754992490189996044) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 99516339626117) (lf 9371756720948718764056) (lf 936857587298123844) (lf 99516339626117)) (node (lf 135802505339063) (lf 9298023804341949300790) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108003719927611542) (lf 1130538758749208632) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140753999036600) (lf 1098959680723746836) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 221203) (lf 9371765730346996776988) (lf 221203) (lf 221203)) (node (lf 4094074909) (lf 140754333794312) (lf 4094074909) (lf 4094074909)) (node (lf 794719) (lf 630578716770140168) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 936849887629606934) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3457357) (lf 1108013059601661984) (lf 9597689991)) (node (lf 103915728511141) (lf 139651667968076) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028807) (lf 792718756635082774) (lf 7047028807) (lf 7047028807)) (node (lf 15906726059) (lf 140751448113160) (lf 15906726059) (lf 15906726059))) (node (node (lf 11678113930) (lf 3506559) (lf 1153049059096592422) (lf 11678113930)) (node (lf 1482805) (lf 7896017206044386557996) (lf 1482805) (lf 1482805)) (node (lf 14027423944) (lf 1130511269750145062) (lf 14027423944) (lf 14027423944)) (node (lf 112434676543674628493180980) (lf 8781325797102559870990) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10256777044238889312274) (lf 7822338305145354944536) (lf 9076861041537218084932) (lf 10256777044238889312274)) (node (lf 31339772813337) (lf 9371900858127027437632) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549291054145536024) (lf 114362498113606) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 141304224653533) (lf 8781442893991406600212) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117414155484147122316) (lf 9371900838335818137628) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 114359612309516) (lf 4362592311) (lf 4362592311)) (node (lf 140752589652176) (lf 6051207670890045292552) (lf 140752589652176) (lf 140752589652176)) (node (lf 3277077) (lf 140751448227862) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205143286557491204) (lf 3490139) (lf 936845490522554404) (lf 9740205143286557491204)) (node (lf 61026184060967) (lf 138550008840236) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035209) (lf 137999849668640) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307900154029) (lf 8781289767206029213708) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1543675923) (lf 98966247473176) (lf 8560181059691454447664) (lf 1543675923)) (node (lf 134702322573477) (lf 9372080991117006307372) (lf 134702322573477) (lf 134702322573477)) (node (lf 7852433429) (lf 1130504673351368752) (lf 7852433429) (lf 7852433429)) (node (lf 69826975031351) (lf 6493992582353198022670) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1253401) (lf 116558702215196) (lf 9076861042636729712710) (lf 1253401)) (node (lf 864792845495992472) (lf 1130481580922486792) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827019) (lf 130855843618926) (lf 1827019) (lf 1827019)) (node (lf 9445881521099734106334) (lf 1153056754470141972) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125906229502117) (lf 98967589650476) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568176) (lf 85221680873486) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258149) (lf 1062924286098145288) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 1062939679260966944) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3375405) (lf 114360349671456) (lf 155653)) (node (lf 125356406513796) (lf 116559775957036) (lf 125356406513796) (lf 125356406513796)) (node (lf 106115691389105) (lf 792718756098211854) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852564517) (lf 6789140484234552836104) (lf 7852564517) (lf 7852564517))) (node (node (lf 109960357789828) (lf 3473761) (lf 9076590807967389319204) (lf 109960357789828)) (node (lf 91277957943850287122169870) (lf 112161863598126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044949476249731208) (lf 138001057775648) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1135037413930598604) (lf 7305586270103599759372) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12013723795) (lf 117657945423896) (lf 1153030368069730352) (lf 12013723795)) (node (lf 134702591025317) (lf 7822284274044454305838) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 114361021718576) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798732086115580952630) (lf 936845489046159374) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 18143619768329) (lf 94568469331996) (lf 1153055658313941062) (lf 18143619768329)) (node (lf 516139) (lf 85221278220296) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 17181925584) (lf 1728667) (lf 1728667)) (node (lf 17249067261) (lf 882787994900365334) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1409392645) (lf 3309881) (lf 882806686598234144) (lf 1409392645)) (node (lf 126455515504774) (lf 105565196386356) (lf 126455515504774) (lf 126455515504774)) (node (lf 11953940565911115702276) (lf 140747891392526) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7047274567) (lf 9002803816279254106120) (lf 7047274567) (lf 7047274567))) (node (node (lf 1946263557) (lf 3457393) (lf 1071971071530221604) (lf 1946263557)) (node (lf 8781505959783715618958) (lf 116560447045686) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082829) (lf 135248185573408) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712696983726) (lf 936845488911941644) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516071190675) (lf 6641602569237720039448) (lf 1153029269094957112) (lf 99516071190675)) (node (lf 65424767508503) (lf 9298077846437966217268) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 114361558589496) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001705) (lf 1153052356020912142) (lf 17249001705) (lf 17249001705))) (node (node (lf 84122774184073) (lf 9371729701549977747484) (lf 1153056760107286632) (lf 84122774184073)) (node (lf 2056371) (lf 1044920334828765192) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 1108016360619688046) (lf 15101305037) (lf 15101305037)) (node (lf 3285391) (lf 7231871356900223533078) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3227973) (lf 1062958370958917664) (lf 1105927)) (node (lf 33538393350181) (lf 117660629778496) (lf 33538393350181) (lf 33538393350181)) (node (lf 118210990497927) (lf 1044920335634071572) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 9076680864566774104072) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891447050372) (lf 3391869) (lf 7305793449980110340134) (lf 918828891447050372)) (node (lf 105564995961004) (lf 123159664394326) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854107422429315212) (lf 1130531060825522212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662547) (lf 1153049057351761932) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822122132367603810436) (lf 9371765728147973521432) (lf 9076689904751377694788) (lf 7822122132367603810436)) (node (lf 135801968418967) (lf 9371900852629469298742) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839167513) (lf 114362363895876) (lf 5839167513) (lf 5839167513)) (node (lf 1007731) (lf 936838892378947604) (lf 1007731) (lf 1007731))) (node (node (lf 18143888187405) (lf 8265006121918684200988) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559221) (lf 137998104789004) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 639585916024897544) (lf 15101321431) (lf 15101321431)) (node (lf 3457291) (lf 1153022669743390742) (lf 3457291) (lf 3457291)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 140753461166112) (lf 11208351879)) (node (lf 103915460010125) (lf 138552827412566) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259970569) (lf 138002669158422) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1153051256106614792) (lf 1941613) (lf 1941613))) (node (node (lf 3288457229) (lf 6641530511643681980440) (lf 8560118009296671146032) (lf 3288457229)) (node (lf 33538930286629) (lf 7527136367765052981292) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839167571) (lf 1130531060959739942) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576181) (lf 792711602964267022) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615582834823) (lf 9298122867041077215256) (lf 1062963874557165638) (lf 100615582834823)) (node (lf 1405158271937314840) (lf 9371909869724328706120) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 761883) (lf 1130533262130511942) (lf 761883) (lf 761883)) (node (lf 9335178535360133824700) (lf 7305793440084505690132) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 53330676293661) (lf 1474612) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341871) (lf 1130533258238197772) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 936831194992132104) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 1153051257046138902) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3522861) (lf 1107976775717404704) (lf 1106053)) (node (lf 56628540203047) (lf 139649520484396) (lf 56628540203047) (lf 56628540203047)) (node (lf 9445602264933595545776) (lf 1130511268139532302) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638241477) (lf 6494001586253917896712) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3162467) (lf 7305793448880598712356) (lf 1138699)) (node (lf 97318524477583) (lf 100067638165556) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772262603) (lf 138001997414432) (lf 15772262603) (lf 15772262603)) (node (lf 9298226494919463764140) (lf 792710503452639244) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 94568200896536) (lf 1098992670099800112) (lf 1220629)) (node (lf 134702322458773) (lf 7896026217641687826484) (lf 134702322458773) (lf 134702322458773)) (node (lf 990909030104334484) (lf 1062946279485440048) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783975) (lf 8781478919489890746382) (lf 17114783975) (lf 17114783975))) (node (node (lf 1677910025) (lf 109961632350236) (lf 1099005866386817128) (lf 1677910025)) (node (lf 94905178124558540946620442) (lf 747682759421771784) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 1130537662458789992) (lf 1810525) (lf 1810525)) (node (lf 17249067201) (lf 1062931982679539734) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 1062950674377408544) (lf 4630683653)) (node (lf 3154485291) (lf 117659824472116) (lf 3154485291) (lf 3154485291)) (node (lf 125908377215173) (lf 137998641659924) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 7305739390291907379208) (lf 7449927719) (lf 7449927719))) (node (node (lf 5167751181) (lf 3277173) (lf 8707908128071660404772) (lf 5167751181)) (node (lf 3288719405) (lf 139650862661696) (lf 3288719405) (lf 3288719405)) (node (lf 121510062301381) (lf 17181925408) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712696983726) (lf 7305739392490930634764) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136283283) (lf 9297933715856727310360) (lf 9076689898154307928120) (lf 117110136283283)) (node (lf 65424633159703) (lf 9371900851529957670964) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 1062950677531951160) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248985273) (lf 1153003977911222292) (lf 17248985273) (lf 17248985273))) (node (node (lf 84122707067016) (lf 7822230220953321111580) (lf 1153056760375722092) (lf 84122707067016)) (node (lf 9224227824150015983770) (lf 1071941932593037320) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 1108019659154571380) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 1153012774138593302) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 140750776483872) (lf 4764803079)) (node (lf 59926403915789) (lf 112163608428616) (lf 59926403915789) (lf 59926403915789)) (node (lf 126457260597382) (lf 1071941933398343700) (lf 126457260597382) (lf 126457260597382)) (node (lf 15638257865) (lf 8707754990291166740488) (lf 15638257865) (lf 15638257865))) (node (node (lf 1171471) (lf 3506557) (lf 936857585284857894) (lf 1171471)) (node (lf 3691421747) (lf 6641611587432091074604) (lf 3691421747) (lf 3691421747)) (node (lf 7449862215) (lf 1130534359360454692) (lf 7449862215) (lf 7449862215)) (node (lf 9224480056519836713138) (lf 6493920524759159963662) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230220957885309060) (lf 7896071238244798824472) (lf 1098992671441977412) (lf 7822230220957885309060)) (node (lf 9076653869361651925158) (lf 9371846814931498893376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510256201) (lf 1062957274601717828) (lf 6510256201) (lf 6510256201)) (node (lf 2056427) (lf 7305658332095684329492) (lf 2056427) (lf 2056427))) (node (node (lf 85837127663780156267462668) (lf 9298059818845317169180) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058221) (lf 1130500272888872972) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348640) (lf 666607513789169672) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3457297) (lf 1153029266813255702) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3211609) (lf 7231871364596804927524) (lf 13356032135)) (node (lf 8707709976289488486564) (lf 95669054717996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 110514274869385) (lf 1130534358420930582) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389501029) (lf 1153056753664835592) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214699017) (lf 7895909108658213191704) (lf 936856486444302384) (lf 2214699017)) (node (lf 64324987297813) (lf 7527172396562072010796) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 1130534359494672422) (lf 14295916691) (lf 14295916691)) (node (lf 16443547861) (lf 114358739009550) (lf 16443547861) (lf 16443547861))) (node (node (lf 118209782145159) (lf 94568469331996) (lf 140751448621126) (lf 118209782145159)) (node (lf 106115288719513) (lf 9371909876321398472788) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608356753915930) (lf 1107994370387132486) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544902398014) (lf 8707754996888236507156) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6510092321) (lf 1671244) (lf 6510092321) (lf 6510092321)) (node (lf 12819292335) (lf 1130537656284774412) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 1153003977105915912) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 747687700647411744) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3522863) (lf 891809487940616224) (lf 1204359)) (node (lf 1324114369164140550) (lf 109962840309806) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1153027620096901296) (lf 138002669092878) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906676901) (lf 9076545756577952743432) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 3178857) (lf 1153029267752779812) (lf 13624254603)) (node (lf 131403519221903) (lf 116560312827956) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 138004279394336) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 140746883858444) (lf 8523735087) (lf 8523735087))) (node (node (lf 46732801155093) (lf 105563317338136) (lf 9003074054247129382960) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 7822284277342989189172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653250196) (lf 1098975076504469552) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577781943) (lf 8560181040999756775438) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214797333) (lf 138548935098396) (lf 1099008065410072684) (lf 2214797333)) (node (lf 1548443) (lf 828747552714588168) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 1130534364192292972) (lf 6510321693) (lf 6510321693)) (node (lf 141304224555201) (lf 140747554947094) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 891820483057057824) (lf 11074084997)) (node (lf 11745452171) (lf 112162400469046) (lf 11745452171) (lf 11745452171)) (node (lf 954875284611965060) (lf 792714901499109396) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16040927463) (lf 9076626821371245559816) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093899) (lf 3252619) (lf 1153051257985663012) (lf 112710479093899)) (node (lf 401455) (lf 138551887888456) (lf 401455) (lf 401455)) (node (lf 130306155323533) (lf 1130504672546062372) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315726385) (lf 8707745985290935238668) (lf 7315726385) (lf 7315726385))) (node (node (lf 99516071190661) (lf 7527082313574408159256) (lf 9076861034940148318264) (lf 99516071190661)) (node (lf 135802102669491) (lf 7527136373262611120182) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553951430) (lf 1130534360702631992) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153056760913526968) (lf 891794094777696276) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 101165338624136) (lf 7084369465202851627036) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362575901) (lf 1107970729612066824) (lf 4362575901) (lf 4362575901)) (node (lf 16980353181) (lf 140753998405750) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 9076590800270807924758) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617434119) (lf 3342663) (lf 134154378182688) (lf 2617434119)) (node (lf 97318390292645) (lf 116561923440716) (lf 97318390292645) (lf 97318390292645)) (node (lf 4899528773) (lf 140754333892628) (lf 4899528773) (lf 4899528773)) (node (lf 7449976939) (lf 1044949471886901256) (lf 7449976939) (lf 7449976939))) (node (node (lf 95667109314694) (lf 3408255) (lf 1044949473900167206) (lf 95667109314694)) (node (lf 12282388627) (lf 7379508371979579588652) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 792724804284579878) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724936101522781798452) (lf 6789077437138304417806) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 47832446984211) (lf 7822320290746845429784) (lf 9076843027138708570180) (lf 47832446984211)) (node (lf 9076653868811560468630) (lf 7896161332227578953792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792315561036808216) (lf 1130537660042870852) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 14020088513050675216444) (lf 936845489448812564) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 990878240020267148) (lf 9371864809538799108124) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091053) (lf 1130511268005314572) (lf 16980091053) (lf 16980091053)) (node (lf 123709958095056) (lf 8707529810309797806088) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522835) (lf 1153030366324899862) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4899020807) (lf 3359067) (lf 6789194542823244169252) (lf 4899020807)) (node (lf 8707709976289488437388) (lf 112161729380396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035269) (lf 140754333909014) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792233005) (lf 6493893502061884063756) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1225005487863463944) (lf 1245208) (lf 9076680886557006659632) (lf 1225005487863463944)) (node (lf 101716973740197) (lf 9298077842039919706156) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 140748629696550) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 1098956382188863502) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7896026202252887867526) (lf 105563585773596) (lf 9076843028238220197958) (lf 7896026202252887867526)) (node (lf 12953526453) (lf 698134917183275016) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 138004280246376) (lf 2056413) (lf 2056413)) (node (lf 141304358953151) (lf 9076843000750429503508) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1315106070263537668) (lf 2064508) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1581121) (lf 698139315632504846) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 891787497707929608) (lf 7315726437) (lf 7315726437)) (node (lf 3260709) (lf 891802890870751264) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 872488965) (lf 3424567) (lf 1071953475719790624) (lf 872488965)) (node (lf 127005338427527) (lf 123156980039726) (lf 127005338427527) (lf 127005338427527)) (node (lf 11953940565911115726917) (lf 1071941932995690510) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 9003074085041038983332) (lf 7305703361494888349704) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1155085) (lf 3342697) (lf 9076689887159191650340) (lf 1155085)) (node (lf 7010555477762724118670) (lf 139650057355316) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124496039062568972) (lf 138004682096672) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735087) (lf 8560027917512914272268) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980840616371656237074) (lf 117657945423896) (lf 7305793459875714990136) (lf 83418980840616371656237074)) (node (lf 31339772796967) (lf 7822320306140008218676) (lf 31339772796967) (lf 31339772796967)) (node (lf 7986667591) (lf 140749299908635) (lf 7986667591) (lf 7986667591)) (node (lf 9372058511608756486326) (lf 1071971070053826574) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 31338296188937) (lf 7822194192156302082076) (lf 140753864622196) (lf 31338296188937)) (node (lf 1564827) (lf 891797947497889800) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 1130538762238869612) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 936838892513165334) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 1107993268392067104) (lf 13221601413)) (node (lf 26941055131685) (lf 139650191573046) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 891797948303196180) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 8560172030501967134728) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835717) (lf 3449251) (lf 8707655927592038826022) (lf 112711552835717)) (node (lf 532529) (lf 117661971955796) (lf 532529) (lf 532529)) (node (lf 8707854109071898132676) (lf 1130512369127571492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 202317388120112) (lf 9076689873965052117004) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 117108525670533) (lf 7084369463003828371480) (lf 8560181070686570725444) (lf 117108525670533)) (node (lf 101717107859607) (lf 7896107283534492270646) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553853078) (lf 140749837656120) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140753864818872) (lf 1107966880112705556) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1286299) (lf 7379562406379015110684) (lf 1286299) (lf 1286299)) (node (lf 8389107765) (lf 698136016963354636) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 6493884492663606050824) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 8560117995003019984918) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3490125) (lf 140753058463776) (lf 10134560903)) (node (lf 97318390243469) (lf 117661971955796) (lf 97318390243469) (lf 97318390243469)) (node (lf 4899528713) (lf 1130500273559961622) (lf 4899528713) (lf 4899528713)) (node (lf 16040943819) (lf 8707908112678497615880) (lf 16040943819) (lf 16040943819))) (node (node (lf 11678113926) (lf 3539327) (lf 9076861025044543668262) (lf 11678113926)) (node (lf 31339638579237) (lf 9297969755648862617644) (lf 31339638579237) (lf 31339638579237)) (node (lf 15034097868) (lf 891803996086911014) (lf 15034097868) (lf 15034097868)) (node (lf 13724936101521842143284) (lf 9076473702282449567758) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 84023517546404981246148614) (lf 7896125281440327368728) (lf 1153051260133146692) (lf 84023517546404981246148614)) (node (lf 35737953558553) (lf 8265105220901695832128) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549291054011318296) (lf 138002669551686) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 9445872513900345131228) (lf 7231952420594004721684) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2214830105) (lf 9371909845535072895004) (lf 2214830105) (lf 2214830105)) (node (lf 4362592303) (lf 138002669076492) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 6124994647185017716744) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 8707908120375079010326) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110511187370119) (lf 3539291) (lf 8560081973902582349860) (lf 110511187370119)) (node (lf 61026184060943) (lf 139649520484396) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476249747652) (lf 96760244731931) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127590605) (lf 7231790286609372577804) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 82814444134824463330082835) (lf 100065759117336) (lf 8707755012281399296048) (lf 82814444134824463330082835)) (node (lf 134702322573461) (lf 7084369475098456277038) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 882802294390292528) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086116386390102) (lf 936838891976294414) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 18143619768341) (lf 117658213859356) (lf 1153051260267364422) (lf 18143619768341)) (node (lf 516157) (lf 698139315229851656) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 138004682899566) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106302) (lf 738672804677025814) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125906229436549) (lf 100067101294636) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208975238779568160) (lf 738675560569667598) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852630117) (lf 1071931485487104008) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 1107975676205760544) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155655) (lf 3391789) (lf 1044926379994693664) (lf 155655)) (node (lf 1026919682631049348) (lf 117659287601196) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 106115557171377) (lf 1130500273023090702) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778560549) (lf 936838891573641224) (lf 6778560549) (lf 6778560549))) (node (node (lf 900803497552822404) (lf 3490145) (lf 1153018272636338212) (lf 900803497552822404)) (node (lf 91277957943850287122137102) (lf 116559910174766) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 630859) (lf 107762541953056) (lf 630859) (lf 630859)) (node (lf 1135037413930598572) (lf 936831195260567564) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14161207443) (lf 123155503644696) (lf 1044949474571255856) (lf 14161207443)) (node (lf 134702591025301) (lf 9371864819434403758126) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 138002669371440) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783987) (lf 8781442890692871716878) (lf 17114783987) (lf 17114783987))) (node (node (lf 31338296188951) (lf 98966515908636) (lf 1153056757825585222) (lf 31338296188951)) (node (lf 516123) (lf 137997836353544) (lf 516123) (lf 516123)) (node (lf 2056395) (lf 1062977065811017832) (lf 2056395) (lf 2056395)) (node (lf 141304359002337) (lf 891795194289324054) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2483134469) (lf 3326265) (lf 891813885987192864) (lf 2483134469)) (node (lf 126456052375686) (lf 109963242962996) (lf 126456052375686) (lf 126456052375686)) (node (lf 117111747322053) (lf 140754333843470) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 9076590792574226530312) (lf 7047274535) (lf 7047274535))) (node (node (lf 3020005381) (lf 3482023) (lf 1098992669294493732) (lf 3020005381)) (node (lf 8781505959233624260750) (lf 117659958689846) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 17180131355) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877742) (lf 8560081960708442816524) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108257235091) (lf 7084324427007554584600) (lf 936857586492817464) (lf 117108257235091)) (node (lf 30239992635415) (lf 9371864822732938641460) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038389123694614) (lf 138002669436984) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249001657) (lf 675621310113693716) (lf 17249001657) (lf 17249001657))) (node (node (lf 101715094462613) (lf 7084360458003596869660) (lf 9076870070726705397868) (lf 101715094462613)) (node (lf 1400987) (lf 1130531058946473992) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 1130538762373087342) (lf 16980386013) (lf 16980386013)) (node (lf 3293443) (lf 7305658333195195957270) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3260741) (lf 1071965570347876384) (lf 1006706695)) (node (lf 26941055082509) (lf 123158187999296) (lf 26941055082509) (lf 26941055082509)) (node (lf 127007083520135) (lf 1130531059751780372) (lf 127007083520135) (lf 127007083520135)) (node (lf 15503777959) (lf 1153029265873731592) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828892453707914) (lf 3416479) (lf 8560172046994641551398) (lf 918828892453707914)) (node (lf 12886352046) (lf 138552827412566) (lf 12886352046) (lf 12886352046)) (node (lf 8707854109071898083468) (lf 1062939682415673380) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662515) (lf 9076861010750892507148) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230220957885309074) (lf 7379562404179991855128) (lf 1153030369411907652) (lf 7822230220957885309074)) (node (lf 105015642742935) (lf 9372080996614564446262) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510272585) (lf 138002669535300) (lf 6510272585) (lf 6510272585)) (node (lf 2072827) (lf 8560027921910960783380) (lf 2072827) (lf 2072827))) (node (node (lf 85837127537679366701088780) (lf 9298023790048298139676) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953559213) (lf 738675560435449868) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 8707502788712033533960) (lf 17114603743) (lf 17114603743)) (node (lf 3244301) (lf 7305793441184017317910) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 1108019656671526944) (lf 13355835527)) (node (lf 130304812884133) (lf 139652339056726) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047028745) (lf 1130531059885998102) (lf 7047028745) (lf 7047028745)) (node (lf 8389501035) (lf 9076870015751124008968) (lf 8389501035) (lf 8389501035))) (node (node (lf 2214715401) (lf 6715317487938654404632) (lf 8707691961886615994416) (lf 2214715401)) (node (lf 31339638464533) (lf 7822284272944942678060) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704933395) (lf 1062940781927301158) (lf 5704933395) (lf 5704933395)) (node (lf 16980549861) (lf 828740400520101902) (lf 16980549861) (lf 16980549861))) (node (node (lf 118207768879239) (lf 9371909843336049639448) (lf 1071971073811923014) (lf 118207768879239)) (node (lf 106115288719541) (lf 9298113888429124780108) (lf 106115288719541) (lf 106115288719541)) (node (lf 778315) (lf 1071965573368102982) (lf 778315) (lf 778315)) (node (lf 2089087) (lf 8560172037099036901396) (lf 2089087) (lf 2089087))) (node (node (lf 4362346521) (lf 1490998) (lf 4362346521) (lf 4362346521)) (node (lf 12953575607) (lf 1071941932861472780) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 8707538817509052563464) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 9076897045045469675542) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 140748628738080) (lf 1138821)) (node (lf 1324087980348203014) (lf 98967723868206) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1153027620231151800) (lf 891797947900542990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 6789149491433807593480) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 3195235) (lf 936856485638996004) (lf 1006739467)) (node (lf 131403519221927) (lf 105565196386356) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 13959913504) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413527748780) (lf 114358604791820) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 29139004465171) (lf 95667712540696) (lf 1107999869354557488) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 9371765743541136310324) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364884) (lf 1130533260654116912) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783959) (lf 7305793436785970806798) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410071) (lf 112160655638556) (lf 1108013065641574504) (lf 3825410071)) (node (lf 1564861) (lf 1130494775062216712) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1130538761970434152) (lf 6510321749) (lf 6510321749)) (node (lf 141304358772929) (lf 1071939182068498454) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 1071957873766367264) (lf 4630814725)) (node (lf 11745468587) (lf 138550545711156) (lf 11745468587) (lf 11745468587)) (node (lf 125908377247941) (lf 738675560972320788) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798663) (lf 936849886690082824) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217805837) (lf 3342709) (lf 9076843009546522525732) (lf 42334217805837)) (node (lf 3288719405) (lf 116561655005256) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323589) (lf 1130494776941264932) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976937) (lf 8707691942095406694412) (lf 7449976937) (lf 7449976937))) (node (node (lf 86321931657349) (lf 9371720692151699734552) (lf 1153030368606601272) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 9371909858729212428340) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 1062950675384467512) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443580601) (lf 792714901499150356) (lf 16443580601) (lf 16443580601))) (node (node (lf 101165338640532) (lf 7896017197248293535772) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548349) (lf 1130534357481406472) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 1130538762775740532) (lf 14832803997) (lf 14832803997)) (node (lf 3416479) (lf 6789194535126662774806) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543626759) (lf 3211591) (lf 127557308317728) (lf 1543626759)) (node (lf 90671650296583557193433100) (lf 117661166649416) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035945575462789254) (lf 1130534358286712852) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638241481) (lf 9002902895471056437256) (lf 15638241481) (lf 15638241481))) (node (node (lf 122891) (lf 3539325) (lf 8560181054193896308774) (lf 122891)) (node (lf 12282405043) (lf 9297942734051098345516) (lf 12282405043) (lf 12282405043)) (node (lf 7449665551) (lf 1130537657895387172) (lf 7449665551) (lf 7449665551)) (node (lf 2007157) (lf 7305577264003856629774) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 8265006119719660945432) (lf 1107999870696734788) (lf 1237015)) (node (lf 9076653869361651925142) (lf 7822338327135587500096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510256153) (lf 1130533261996294212) (lf 6510256153) (lf 6510256153)) (node (lf 2072701) (lf 8560036929110215540756) (lf 2072701) (lf 2072701))) (node (node (lf 103914386137229) (lf 9371846795140289593372) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 828747552983023628) (lf 12685058205) (lf 12685058205)) (node (lf 141302345490641) (lf 6493920521460625080328) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490065) (lf 936857584211116054) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7305658333200028598407) (lf 3277145) (lf 7305658340891777351716) (lf 7305658333200028598407)) (node (lf 8707655931444491223180) (lf 98967589650476) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035271) (lf 1130537656955863062) (lf 128107132035271) (lf 128107132035271)) (node (lf 8389501005) (lf 5460875833932270125068) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288440841) (lf 8264843990133075312664) (lf 8560172052492199690288) (lf 3288440841)) (node (lf 93091568025198314593337380) (lf 7896107278036934131756) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 1130537658029604902) (lf 16309215443) (lf 16309215443)) (node (lf 16443547829) (lf 1044913185855111182) (lf 16443547829) (lf 16443547829))) (node (node (lf 819738705199775878) (lf 95667980976156) (lf 8707908146763358076998) (lf 819738705199775878)) (node (lf 12953526455) (lf 9372081013107238862932) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 1130538759688732742) (lf 1827037) (lf 1827037)) (node (lf 14093884496544365527102) (lf 1044949472692207636) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1351717) (lf 1736788) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 1107970729880502284) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 792708304429383688) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 792723697592205344) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 114361020842016) (lf 1204363)) (node (lf 10847144912193109417990) (lf 112161863598126) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1613893) (lf 1130531059349127182) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 1153012773199069192) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3211625) (lf 936857585150640164) (lf 13624270987)) (node (lf 105015105872015) (lf 117659824472116) (lf 105015105872015) (lf 105015105872015)) (node (lf 42336231399437) (lf 129752774836256) (lf 42336231399437) (lf 42336231399437)) (node (lf 909359) (lf 6493992581253686394892) (lf 909359) (lf 909359))) (node (node (lf 29139004465157) (lf 109961363914776) (lf 9076861030542101807152) (lf 29139004465157)) (node (lf 9002857884217955877012) (lf 7896071253637961613364) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1130537658700693552) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 8781541969884674048014) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759285257) (lf 6641602571436743295004) (lf 1108015264664830060) (lf 31337759285257)) (node (lf 2056381) (lf 1130504670667014152) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 1099008061853302892) (lf 6241820749) (lf 6241820749)) (node (lf 17248821441) (lf 6493992586751244533782) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 114362363183136) (lf 13221568645)) (node (lf 15772016811) (lf 116560447045686) (lf 15772016811) (lf 15772016811)) (node (lf 1026932878649892996) (lf 792718756500865044) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16577798375) (lf 1153022668803866632) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 3277175) (lf 1153052357497307172) (lf 112711552835723)) (node (lf 4362477613) (lf 139651399532616) (lf 4362477613) (lf 4362477613)) (node (lf 130306960629957) (lf 882795697320525860) (lf 130306960629957) (lf 130306960629957)) (node (lf 202317522370664) (lf 936857583540027404) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 117108257235077) (lf 7822230218754297856024) (lf 1153051259327840312) (lf 117108257235077)) (node (lf 105015777091751) (lf 7822284278442500816950) (lf 105015777091751) (lf 105015777091751)) (node (lf 999917328870719638) (lf 1130537659237564472) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140753999134904) (lf 114359141662740) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1269787) (lf 7527091322972686172188) (lf 1269787) (lf 1269787)) (node (lf 8389140541) (lf 1130538755527983112) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 140754334695542) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 7231952421693516349462) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 3375437) (lf 135253889826848) (lf 4764917767)) (node (lf 97318390292621) (lf 117661435084876) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259987013) (lf 1130493676490096662) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 1062963870396416008) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597698182) (lf 3441023) (lf 1107999868683468838) (lf 9597698182)) (node (lf 16308953267) (lf 7527082324569524437036) (lf 16308953267) (lf 16308953267)) (node (lf 123159329734856) (lf 1130500274633703462) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724936101522781667380) (lf 7305586271203111387150) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10256632912558071889926) (lf 7896107267041817853976) (lf 1153049061109858372) (lf 10256632912558071889926)) (node (lf 1515577) (lf 8265096213702441074752) (lf 1515577) (lf 1515577)) (node (lf 1549291054145634328) (lf 1130538759554515012) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 14020088513050138345532) (lf 8560081965106489327636) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 990895282651873428) (lf 7896161312436369653788) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091037) (lf 891797947766325260) (lf 16980091037) (lf 16980091037)) (node (lf 140752589668572) (lf 1153002877594271752) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178773) (lf 1044949472826425366) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1677795333) (lf 3391835) (lf 7231916400593078714404) (lf 1677795333)) (node (lf 1433647) (lf 116559775957036) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 90170355646496) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639757) (lf 936826797213990924) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1225005489071439884) (lf 94568200896536) (lf 1153029268558086192) (lf 1225005489071439884)) (node (lf 101716973740181) (lf 9371864818334892130348) (lf 101716973740181) (lf 101716973740181)) (node (lf 7852433477) (lf 140754334040102) (lf 7852433477) (lf 7852433477)) (node (lf 9298262528114529304756) (lf 1107963581577822222) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 963870386017198214) (lf 109961632350236) (lf 1153049061244076102) (lf 963870386017198214)) (node (lf 12416622745) (lf 1130480481410842632) (lf 12416622745) (lf 12416622745)) (node (lf 1810587) (lf 129756331991148) (lf 1810587) (lf 1810587)) (node (lf 141304358887615) (lf 9076861015148939018260) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10773348927599370608644) (lf 2080894) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 35737953509409) (lf 698140415144149006) (lf 35737953509409) (lf 35737953509409)) (node (lf 7852597349) (lf 114358336356360) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 114360215437344) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1409359877) (lf 3178809) (lf 1098975073886666784) (lf 1409359877)) (node (lf 127005875298439) (lf 138550143057966) (lf 127005875298439) (lf 127005875298439)) (node (lf 11953868503918762827780) (lf 1130534357884059662) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1892455) (lf 936845488643506184) (lf 1892455) (lf 1892455))) (node (node (lf 1946263563) (lf 3285391) (lf 1153030367264423972) (lf 1946263563)) (node (lf 8781505959783715651750) (lf 105565330604086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249124504285601153036) (lf 138005084799008) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 140203773485231) (lf 7305658327697637818380) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980840614172431630340) (lf 123155503644696) (lf 936856486981173304) (lf 83418980840614172431630340)) (node (lf 34638441930791) (lf 9298059832039456702516) (lf 34638441930791) (lf 34638441930791)) (node (lf 5839052823) (lf 140749300785200) (lf 5839052823) (lf 5839052823)) (node (lf 17249001717) (lf 140751448162318) (lf 17249001717) (lf 17249001717))) (node (node (lf 2214797321) (lf 9371720694350722990108) (lf 9003074085033454960744) (lf 2214797321)) (node (lf 2056383) (lf 1130512367248523272) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 140754334613612) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 9076536757075279380502) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 140750642249760) (lf 11074183301)) (node (lf 26941055131661) (lf 109964048269376) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839069255) (lf 1130512368053829652) (lf 5839069255) (lf 5839069255)) (node (lf 16040911047) (lf 8707745983091911983112) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552966797) (lf 3187075) (lf 8781442903887011250214) (lf 112711552966797)) (node (lf 106114751783085) (lf 123159530176596) (lf 106114751783085) (lf 106114751783085)) (node (lf 8117504253868195217548) (lf 114360216412196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986913395) (lf 1153030365653811212) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136348821) (lf 7379517368183718068248) (lf 8707755023276515573828) (lf 117110136348821)) (node (lf 135802102669479) (lf 9298059833138968330294) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 140754334187576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 140747420729364) (lf 2056315) (lf 2056315))) (node (node (lf 1269907) (lf 7527136358968959959068) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 698139315498287116) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 936825697433911304) (lf 778327) (lf 778327)) (node (lf 3260681) (lf 8781478923887937257494) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208302727) (lf 3539277) (lf 1099008059235991584) (lf 11208302727)) (node (lf 130304007577765) (lf 123159530176596) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259986953) (lf 1130504671606538262) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 1153049057083326472) (lf 16040943787) (lf 16040943787))) (node (node (lf 95667109314694) (lf 85772107743256) (lf 7231952435987167510576) (lf 95667109314694)) (node (lf 31339638579221) (lf 7084369473998944649260) (lf 31339638579221) (lf 31339638579221)) (node (lf 15034097864) (lf 1130512369261789222) (lf 15034097864) (lf 15034097864)) (node (lf 16980549875) (lf 1153003977508569102) (lf 16980549875) (lf 16980549875))) (node (node (lf 10256777044238889312262) (lf 9371864807339775852568) (lf 9076870048736472842308) (lf 10256777044238889312262)) (node (lf 35737953542169) (lf 9298167925027583557696) (lf 35737953542169) (lf 35737953542169)) (node (lf 778333) (lf 1044943975603830854) (lf 778333) (lf 778333)) (node (lf 9445872513900345131196) (lf 7305739396888977145876) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 53328528777241) (lf 9372080982320913285148) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523358271) (lf 1044920335097200652) (lf 8523358271) (lf 8523358271)) (node (lf 942181) (lf 6493929528659879837704) (lf 942181) (lf 942181)) (node (lf 3162391) (lf 9076843001849941131286) (lf 3162391) (lf 3162391)))) (node (node (node (lf 110511187370117) (lf 3318163) (lf 8707655926492527198244) (lf 110511187370117)) (node (lf 34637770711055) (lf 100067235512366) (lf 34637770711055) (lf 34637770711055)) (node (lf 936859236700815496) (lf 96767425511456) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127590573) (lf 7305577262904345001996) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10134659219) (lf 105563317338136) (lf 8781541988576371720240) (lf 10134659219)) (node (lf 103916265447589) (lf 7527091332868290822190) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 1130511270421233712) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798732086116386390070) (lf 7305658328797149446158) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 13745439023113) (lf 123155772080156) (lf 9076870049835984470086) (lf 13745439023113)) (node (lf 499755) (lf 1130484879457419272) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 138005085552756) (lf 1826971) (lf 1826971)) (node (lf 9445881521099733975230) (lf 747680004065984534) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 98967590576260) (lf 105564659515436) (lf 98967590576260) (lf 98967590576260)) (node (lf 11806208975238779502624) (lf 1130493675953225742) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7315693637) (lf 1107960283042938888) (lf 7315693637) (lf 7315693637)) (node (lf 3260711) (lf 792724797103849504) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155659) (lf 3440941) (lf 1062940778772611104) (lf 155659)) (node (lf 1368103) (lf 123156845821996) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 1130504671069667342) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906709733) (lf 8707601867903835865096) (lf 15906709733) (lf 15906709733))) (node (node (lf 109961364447366) (lf 3514795) (lf 7305739405685070168100) (lf 109961364447366)) (node (lf 97318524510375) (lf 117659421818926) (lf 97318524510375) (lf 97318524510375)) (node (lf 876619) (lf 138001863180320) (lf 876619) (lf 876619)) (node (lf 1067481769849749676) (lf 8707538819708075819020) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161436819) (lf 138548666662936) (lf 1062963873080770608) (lf 14161436819)) (node (lf 103915996881045) (lf 7896161322331974303790) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 1044931880975925296) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880279) (lf 1153018271159943182) (lf 16577880279) (lf 16577880279))) (node (node (lf 2214797335) (lf 100066027552796) (lf 1062977069367787624) (lf 2214797335)) (node (lf 1007679) (lf 738675560167014408) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 1130533264412213352) (lf 1663131) (lf 1663131)) (node (lf 141304359002305) (lf 114359275880470) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 114361557778464) (lf 4630618117)) (node (lf 1035927981531652230) (lf 112162266251316) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125907840344261) (lf 1130485979774369812) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986864231) (lf 1153018270757289992) (lf 7986864231) (lf 7986864231))) (node (node (lf 3020136461) (lf 3539315) (lf 1107999868549251108) (lf 3020136461)) (node (lf 1450033) (lf 109964048269376) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 17181138976) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654017663150) (lf 1153018271025725452) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 99516339626131) (lf 7379472332187444281368) (lf 8560181064089500958776) (lf 99516339626131)) (node (lf 65424633258023) (lf 7896161325630509187124) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 1130531062167699512) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577798329) (lf 6789077440436839301140) (lf 16577798329) (lf 16577798329))) (node (node (lf 101715094462601) (lf 7379508363183486566428) (lf 9076897092324469669996) (lf 101715094462601)) (node (lf 2056363) (lf 1062934733338279944) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 140753461534830) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 9002758787979561713686) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 1098987168514752544) (lf 1543577607)) (node (lf 59926672416805) (lf 138551351017536) (lf 59926672416805) (lf 59926672416805)) (node (lf 126458200129735) (lf 1062934734143586324) (lf 126458200129735) (lf 126458200129735)) (node (lf 1908841) (lf 936857583271591944) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980775231620) (lf 3441021) (lf 8707745999584586399782) (lf 7527046286980775231620)) (node (lf 12886352044) (lf 139652339056726) (lf 12886352044) (lf 12886352044)) (node (lf 7449698375) (lf 1130533259848810532) (lf 7449698375) (lf 7449698375)) (node (lf 16577880275) (lf 1153052355886694412) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230218758660702340) (lf 7527136356769936703512) (lf 1044949475913433156) (lf 7822230218758660702340)) (node (lf 135801968320663) (lf 7822320312737077985344) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272537) (lf 1044942876092203076) (lf 6510272537) (lf 6510272537)) (node (lf 2089211) (lf 6494001592850987663380) (lf 2089211) (lf 2089211))) (node (node (lf 85837127663781805736280084) (lf 9371810766343270563868) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559197) (lf 1130493675819008012) (lf 12953559197) (lf 12953559197)) (node (lf 17114587351) (lf 8781289765007005958152) (lf 17114587351) (lf 17114587351)) (node (lf 3260685) (lf 8707745990788493377558) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 140753998102560) (lf 11208417415)) (node (lf 130303739076749) (lf 139653010145376) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614661) (lf 1062934734277804054) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792478797) (lf 1153052355618258952) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3288457225) (lf 7084252369413516525592) (lf 1153022671488221232) (lf 3288457225)) (node (lf 64325255864357) (lf 9298023798844391161900) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 1130533259983028262) (lf 14430150867) (lf 14430150867)) (node (lf 16980549845) (lf 882783596853854222) (lf 16980549845) (lf 16980549845))) (node (node (lf 118209782161559) (lf 9372080980121890029592) (lf 1098992671576195142) (lf 118209782161559)) (node (lf 101717107974297) (lf 9372081008709192351820) (lf 101717107974297) (lf 101717107974297)) (node (lf 778267) (lf 1130534361642156102) (lf 778267) (lf 778267)) (node (lf 14093884496544902529118) (lf 9076680871163843870740) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6509830169) (lf 1572928) (lf 6509830169) (lf 6509830169)) (node (lf 12953575599) (lf 1130534357749841932) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 8781325793804024987656) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 1153055655092715542) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3408175) (lf 828759092217905184) (lf 1204357)) (node (lf 1324114369164197927) (lf 100067235512366) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1153027620231151792) (lf 1130512367651176462) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443613413) (lf 8560036922513145774088) (lf 16443613413) (lf 16443613413))) (node (node (lf 80396297311661228071944203) (lf 3260771) (lf 8560172045895129923620) (lf 80396297311661228071944203)) (node (lf 105015240155279) (lf 109963242962996) (lf 105015240155279) (lf 105015240155279)) (node (lf 15772246155) (lf 16846028832) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 1062926485121400844) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 98966247473176) (lf 8707908134668730171440) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 7379562419573154644020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 1071953478740197424) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783927) (lf 8560172033800502018062) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143619751945) (lf 116558702215196) (lf 140753059315816) (lf 18143619751945)) (node (lf 1548467) (lf 792718755695558664) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 140753058881640) (lf 6510321741) (lf 6510321741)) (node (lf 17249050849) (lf 1098960780235374614) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 1107986671322202144) (lf 9463472261)) (node (lf 11611234443) (lf 139650057355316) (lf 11611234443) (lf 11611234443)) (node (lf 117111747289221) (lf 1130493676355878932) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 8707691939896383438856) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000834017453136196747268) (lf 3162487) (lf 1153049058962374692) (lf 81000834017453136196747268)) (node (lf 4362477615) (lf 117661166649416) (lf 4362477615) (lf 4362477615)) (node (lf 114912724033677) (lf 792723704772952100) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976881) (lf 7305793435686459179020) (lf 7449976881) (lf 7449976881))) (node (node (lf 99516339658901) (lf 7084360455804573614104) (lf 1044949475108126776) (lf 99516339658901)) (node (lf 101717107957927) (lf 9372080995515052818484) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 1130533261190987832) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248886969) (lf 828743699054985236) (lf 17248886969) (lf 17248886969))) (node (node (lf 828746454143238280) (lf 9297969746852769595420) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575925) (lf 1098963530357309448) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 140753864188020) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 7305703369191469744150) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617368583) (lf 3260743) (lf 129756331606048) (lf 2617368583)) (node (lf 90673421238059478307651620) (lf 138551887888456) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 126458200121478) (lf 1130537656821645332) (lf 126458200121478) (lf 126458200121478)) (node (lf 128108541542600) (lf 9076689871766028861448) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 385039) (lf 3359103) (lf 8781541983078813581350) (lf 385039)) (node (lf 12148170899) (lf 9371729710346070769708) (lf 12148170899) (lf 12148170899)) (node (lf 1504262754990112838) (lf 1130538757407031332) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 68727329415221) (lf 8781316789903305113614) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 47830433718291) (lf 9298023787849274884120) (lf 140751448604740) (lf 47830433718291)) (node (lf 9076626847213796245654) (lf 9298077853035035983936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510157849) (lf 1071964473856475204) (lf 6510157849) (lf 6510157849)) (node (lf 14020088513050675347548) (lf 6789194534027151147028) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 121506572181645) (lf 7822338307344378200092) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091061) (lf 1130504670935449612) (lf 16980091061) (lf 16980091061)) (node (lf 141302345474257) (lf 6789068426640514777096) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522833) (lf 8560181045397803286550) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122313) (lf 3293529) (lf 936839992964333604) (lf 1122313)) (node (lf 8707709976289488486540) (lf 105564659515436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455614601) (lf 1130538756467507222) (lf 114912455614601) (lf 114912455614601)) (node (lf 8389500973) (lf 5534662810227242549260) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288604685) (lf 9297861658262689251352) (lf 8707746005082144538672) (lf 3288604685)) (node (lf 93091568025198314593337364) (lf 9371846803936382615596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1107976778201088038) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 1062927584633028622) (lf 16443416757) (lf 16443416757))) (node (node (lf 963853893275631750) (lf 98966515908636) (lf 8781695123058330501190) (lf 963853893275631750)) (node (lf 12416639129) (lf 137998775836694) (lf 12416639129) (lf 12416639129)) (node (lf 1810643) (lf 140754334302278) (lf 1810643) (lf 1810643)) (node (lf 115457101795695841518534718) (lf 1062963871201722388) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1315106070263595045) (lf 1753174) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 17114325167) (lf 140747891376140) (lf 17114325167) (lf 17114325167)) (node (lf 133056612319460) (lf 828737101985218568) (lf 133056612319460) (lf 133056612319460)) (node (lf 3178789) (lf 828752495148040224) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 80273610948740) (lf 3424565) (lf 1044931877552914464) (lf 80273610948740)) (node (lf 100617059360903) (lf 116559910174766) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412161093) (lf 1062934733740933134) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 6789194527430081380360) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624500363) (lf 3260777) (lf 8560181053094384680996) (lf 13624500363)) (node (lf 131403384938639) (lf 123157382692916) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132458639373) (lf 138004547862560) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735147) (lf 7231862344203410636812) (lf 8523735147) (lf 8523735147))) (node (node (lf 46732801187861) (lf 112160387203096) (lf 9076870037741356564528) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 9298023803242437673012) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839151175) (lf 1107982275759226928) (lf 5839151175) (lf 5839151175)) (node (lf 135805995245751) (lf 9076689875064563744782) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1677893641) (lf 7379472334386467536924) (lf 140753327751276) (lf 1677893641)) (node (lf 1564851) (lf 882790748243132424) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 1130537662727225452) (lf 8389369941) (lf 8389369941)) (node (lf 1157564759124213952) (lf 6789140491931134230550) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 1044942872669356064) (lf 10000375941)) (node (lf 15771984011) (lf 117659958689846) (lf 15771984011) (lf 15771984011)) (node (lf 1026937276696404100) (lf 1130504671472320532) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15638257863) (lf 7305793433487435923464) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 3309943) (lf 7231916401692590342182) (lf 95118293049477)) (node (lf 4362477613) (lf 116561923440716) (lf 4362477613) (lf 4362477613)) (node (lf 121509793800333) (lf 1130511269615927332) (lf 121509793800333) (lf 121509793800333)) (node (lf 202317522370608) (lf 8560181039900245147660) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 117110136316053) (lf 9297969744653746339864) (lf 1153052358839484472) (lf 117110136316053)) (node (lf 105015777091735) (lf 7896071254737473241142) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553951382) (lf 1107986673805738040) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135256306679992) (lf 1062930883167911956) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 237595) (lf 7822239228152575868956) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 140747891343368) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 5239505895649074839560) (lf 6510338135) (lf 6510338135)) (node (lf 3383707) (lf 7305739397988488773654) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4765048839) (lf 3391821) (lf 17181573152) (lf 4765048839)) (node (lf 130303739125925) (lf 138552156323916) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 1130494776001740822) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 1107999866670202888) (lf 15906726091) (lf 15906726091))) (node (node (lf 95667109314694) (lf 3473791) (lf 8707908129171172032550) (lf 95667109314694)) (node (lf 1089971177462849682) (lf 7822230229749414133804) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123159329734856) (lf 1130504672680280102) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724904574675183108148) (lf 8707538820807587446798) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10256777027746147745798) (lf 9371846792941266337816) (lf 9003074065242245660740) (lf 10256777027746147745798)) (node (lf 35737953558581) (lf 9298113881832055013440) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549285556453179416) (lf 140754334285892) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 141304224719085) (lf 8707655917696434176020) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990895282651873420) (lf 9298113862040845713436) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 1130512367516958732) (lf 1564735) (lf 1564735)) (node (lf 140752589668560) (lf 675614713043927048) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195157) (lf 1107999867609726998) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4899151881) (lf 3473755) (lf 7305703376888051138596) (lf 4899151881)) (node (lf 26941189316623) (lf 117659287601196) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595131529) (lf 137999715434528) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639725) (lf 8707502790911056789516) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1225005489071423496) (lf 95667712540696) (lf 936857585955946544) (lf 1225005489071423496)) (node (lf 99517816152213) (lf 9371900847131911159852) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704818709) (lf 828759098861748272) (lf 5704818709) (lf 5704818709)) (node (lf 2023543) (lf 140747018076174) (lf 2023543) (lf 2023543))) (node (node (lf 963870385950048390) (lf 112160655638556) (lf 9003074066341757288518) (lf 963870385950048390)) (node (lf 12953526425) (lf 698136016694919176) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 138004548681836) (lf 1827027) (lf 1827027)) (node (lf 140204310388927) (lf 1153051256911921172) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 99517413499013) (lf 95669054717996) (lf 99517413499013) (lf 99517413499013)) (node (lf 96716463925156082222497824) (lf 1130485979371716622) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7047258181) (lf 1044909887320227848) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 1044925280483049504) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 2483101701) (lf 3211577) (lf 1107982273275625504) (lf 2483101701)) (node (lf 100067236438150) (lf 139649654702126) (lf 100067236438150) (lf 100067236438150)) (node (lf 11953940561512800755716) (lf 1107970730014720014) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7449944167) (lf 8560081958509419560968) (lf 7449944167) (lf 7449944167))) (node (node (lf 3020005387) (lf 3375473) (lf 1044949473765949476) (lf 3020005387)) (node (lf 8781442908838841073806) (lf 109963377180726) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12249124504285601103884) (lf 135247849324571) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 140203773452463) (lf 8707610877302113878028) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980840616371656237060) (lf 138548666662936) (lf 8560172056890246201400) (lf 83418980840616371656237060)) (node (lf 31339772698647) (lf 9371846808334429126708) (lf 31339772698647) (lf 31339772698647)) (node (lf 7986667543) (lf 1130511270958104632) (lf 7986667543) (lf 7986667543)) (node (lf 16577896681) (lf 8781695092272004923406) (lf 16577896681) (lf 16577896681))) (node (node (lf 3825475609) (lf 6715398554930970476572) (lf 9076861061328427384936) (lf 3825475609)) (node (lf 1466539) (lf 114359612276744) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 1099009161364930670) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 1153011674626949142) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 114362497417248) (lf 13221666949)) (node (lf 24741897609229) (lf 112163071557696) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027736550504451858438) (lf 114359612375060) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040911015) (lf 8781532959386884407304) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907278172292) (lf 3219847) (lf 1153018272770555942) (lf 774704907278172292)) (node (lf 105564995961004) (lf 138552693194836) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707800064226900869260) (lf 138002669273124) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 111830139851395719213236274) (lf 1044949472155336716) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 117110136283269) (lf 7896026202248525037592) (lf 8781541999571487998020) (lf 117110136283269)) (node (lf 135802102669463) (lf 9298077847537477845046) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510272597) (lf 891820488761327684) (lf 6510272597) (lf 6510272597)) (node (lf 1024123) (lf 6493992585651732906004) (lf 1024123) (lf 1024123))) (node (node (lf 1269899) (lf 7822284264148849655836) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 698140415009931276) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 8707493781512778776584) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 9002839852772854530070) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 1108015258624950304) (lf 13355786375)) (node (lf 103915728511117) (lf 138552693194836) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028805) (lf 1130511268676403222) (lf 7047028805) (lf 7047028805)) (node (lf 15772246187) (lf 9003074032256896827400) (lf 15772246187) (lf 15772246187))) (node (node (lf 1006739465) (lf 85772107743256) (lf 7305739412282139934768) (lf 1006739465)) (node (lf 64325255864371) (lf 7527091331768779194412) (lf 64325255864371) (lf 64325255864371)) (node (lf 123159329734856) (lf 114360350629926) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662549) (lf 738668406630514702) (lf 16443662549) (lf 16443662549))) (node (node (lf 100615582834835) (lf 9298113859841822457880) (lf 1153055658179723332) (lf 100615582834835)) (node (lf 1405154423445291032) (lf 9372081002112122585152) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 761939) (lf 1130531063107223622) (lf 761939) (lf 761939)) (node (lf 9445872513900345000124) (lf 8560117993903508357140) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4362346525) (lf 1409068) (lf 4362346525) (lf 4362346525)) (node (lf 4228309039) (lf 1130531059214909452) (lf 4228309039) (lf 4228309039)) (node (lf 942183) (lf 6789077433839769534472) (lf 942183) (lf 942183)) (node (lf 3277079) (lf 1153049058022850582) (lf 3277079) (lf 3277079)))) (node (node (node (lf 83572078723204) (lf 3375457) (lf 8781442902787499622436) (lf 83572078723204)) (node (lf 61026049777679) (lf 105564793733166) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 138000520839200) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307497500845) (lf 8559955859918876213260) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013707411) (lf 112160387203096) (lf 9002902917461288992816) (lf 12013707411)) (node (lf 103916265447573) (lf 7896026214343152943150) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 891809493645049904) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798732086116386258998) (lf 7231916388498450808846) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 31337759301653) (lf 138548935098396) (lf 1153052359779008582) (lf 31337759301653)) (node (lf 499739) (lf 698140414741495816) (lf 499739) (lf 499739)) (node (lf 1728715) (lf 138005219770486) (lf 1728715) (lf 1728715)) (node (lf 9445881521099197104318) (lf 792716001010778134) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125356406571173) (lf 109962706092076) (lf 125356406571173) (lf 125356406571173)) (node (lf 11806208975238511067168) (lf 747682759824424974) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7315693605) (lf 140746615422984) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 882796790993436704) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p40922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa262fc81f080e303b407580470092011402180711da23df47bf80738516036a038c0ed01d601240228043051201c480a8eeb24da036a038c28901da03ac038807300920114021925124da3bb4804863d1fd6112c2338ffe9ddb010c32292c71166036c1a38eed1de23bd4310844b0d4a119c32a8ee724fe3bba936d26d1dc20a4c804526d851a0a2c77852519dc63ff480d923b852e036a144c0ed01d60124022804305124054775900305161fde3228222851303ac038807300920114021923b051249443fb92c701b63bb2928d28920091fde322828b1dda11b43fb92bc851348ec07580730092011402192510512036c77042898086191406d8288a4a348ec07680eb00e201cc024804524a23fac936529986760892928c28b0c8a010c144c28908951fde94c82248513119c77387f724a20a2476f84991d923bbc941c03d24bb09743098200a47703b4075807100e6012402580431ffa1914944844f0896405c28a84670c3e40443fb928324763fb427984f51e5a407407e803d0616051c954816724b91f6e1f6877a8f4f1e9c3ed52cb89fa140c2c452c98c720892963c63904451e8e27984368f372074410879b0f4622bc44b92c58e021774324528380024a0a961c2d507554b062d484c0a57f1bbc39b52bd88da4aee31b844ca5730b341a552b7807e051a95ac3b507f94ace01f8507028d4ac6947881ea55f22f444952ad8f4621b42ab529f800a000494f835ea4ef06ec93b52ab81fa05ca94cc16712294a2e1d891c28f031d1c3c0526f913a20827f5c043251240147f590090c7a113c298928b0c42402a936d26d08ce4a6435690069fd7010c94490050c3e4a2c22785e30bd21904805926f092612643fb90071fd60974343528b80864a2480285f70a2a14c4945900aa553191407680eb00e201cc02280431dc60a5c944844f2036405c28a85310bee187c80f928ba4de124c9458648a54f1564952c5c909b54a8e0208016a543139c2c4529f823a1f5c40f529d88d24a1a94dc611096a10e294cc4ad09b148d694a8648983b001400092348faf22fc3eb4c1b983a306c2c4529783e64a569478894a52718640208434908f21f4423523b89ee0014000923aa46b047491a8556a52321ac947c8bf0fe14a3628a8556a517225c3d184db10da17242ac528988da4a1e31b844aa50b13dc4a9528181fe0eaa3fbc61f0bee000492886490156226c0f887ab8f561fda04cc1bf01310a2627b9280850f0a2414383aaa50300042fb861f25014a0e2fb92818c9248bc210523b8aae48ec43588bf01521f5c08c527f893248ca93ec89724f722744365279812a035293bc589072a076288bc61f0c42445a93ac645053949ce17c86170d8a1bd28efc01502ed218e8ef8862a4e31954350526f8c4248ca936cee720220a2c7ff526b8c8a112a934c6430449499e07e816ca1fb1ab487e526589a6174a8ddc5a72375498e1e881d4a4c304ec0948016a4bf049409a8016a4bb404c4598ffc83ab16b40ea525b8b52142a92cc641089d495e43385caa4ab191422752438376490a459c645044d1f1645987c4a4a70f2420752518c3e48ca920c1bb2481217e468885ea49f047442287d9913a1f62926c5a3097948d691a87d6a4971d143b05249917e2102923c645044949163f288808f631ec44314805918a2012433d1cf11011ebe3d78866a45706ec91552438b6249061e381d6a47f211c43e87f4a47b0f14905523b8002107491cc557246f210491ac8bf10d546f62d891bca45716cc915477b8e8e1dea919c0010bee107c918c649245f210445f8894a45b06fc06a522b87aa075a914c6550d09227e44f86b6a44f205c45d88c6a44b08b414e52238bd617b435052218bc61794350521f8fd6232a90ec09b0cc6482a90dc691242a233e35c889f919e234444f5219827e10bc28948a38f62228a8f9c3bd23e5485e8e588c0a42b1d042e086910ecd484e1e28408a38f0dc48e3521186a6483e1cf82a4a41b02e40eb520b845a09ba8e1c7410d22470a904c7f9117a20fa903c391054948162468588a4071d141e986810ec5479e39f91e6a4030164041800d01a947a61ec91e8a3ff1edc1fd51fd906a1f9646287e48f9b1edc1fc47b3907203d43d987cc902b231440a51d1a3a21aea8fdc2bb07f947e608586cd0a1947de034844aa3eb19bc12851f38b3e19bc3aa51f1859a472611683cb0755230e0db859f038d1ede8e788348f5b1cfc1df866f0d6e227c45087b70f5a217c46187550aba47228f7c3cd025e10028f6c2c504dd47ae0eb81d3079a051a8f4c2cb0659479e2cf8752a3cb04dc0d951e38c2a10da8f0c7ef0d5322f43fc46a78d4e17a435440d981b2004406d483b91b60fe43dac7b51075204e3da881291171e6c44585e0a3b7476c3b651df914a235a8eec1630361476e46b8811914a20428ecc283113e2036468880ca3af03f400b51d589ce14328e9c6b70eaa474645091cf918a230a8e6c05901a9472e46888cea393158426851c7878610228e2c3cb04d5470e1ee85c10eda47061fe91bf919e234441951bd837602f48ddc3d103ad1fae3d987eaa37306dc05381c901ea46de3f288c50f9146d62dc85ca83ab06ec09881d4880306ec0ea43ff88020dec1ff51b3836e164c1d981e3038d46c615886950d7146be1ad83d907fd46b633083a50b11) (ReplayFast.packedGroup 6 0x4e82a16d079285703c47fa542982ce06c2a13c319044950962528588a8471a84a10c7050bdd507e02593e6a83b11a4327541b8a2a113aa0cc8311171223645f888d0bc1505e43e88b6915f22f445753b38e2a113a982c60b21194a3631b928d08d2423401093b2a51b1134982928ca82b429439490a8a60b13cc982541380924c963179324a8231954343540f867a0892a06c0210841502e32a86a4a557069495553e3a7c64b1a9f9d3f306c150262988f9a8ee31dc43535407a112501639790a8a60b13d427c908d260a3d0aa01c23507555006846846908954c5698a8840a7ff07340a447038a3e057237fc7030bbe1bfa9fec02127694fee317832b04254f8e9f1828b27f3428c2668efaa7ef18c410953f58c724a629f9c3f51fe94fc60cd8ff4a7df09dc10853ed84ea03729f5c36f12354fa614b90a2a7cb4f9485353e78c5a146c21f53e58e4642a29f1c28d258d432e7fa90cb27c6381402f845921294f8e072845d1df6019484a50cb80864f8c702805f00ba016483790cb1df64d4445e88930c914f8e7fa90a101ca03c477d90790d5a428c9f0c29301b14f7e1958725214d4f7644c8648a7b74ba49c353d98c4a0c7c9c39313278d4f5e12f93d584aa0eaa9e9d24910994f461828146a79f21f43ff53cd8af212ea9e5c2610186124c25c908d0042107a9e4c00b002217cc85085f704c2423425c80c2a78f17cc32453c5a5f6224a9e1c4cd21454f0619f90a6a77f06747fa53bd9fea4eee00e8f4301fa4e8c00c80e51df6024400b53b984be073419c53b784f208429dac601276713d421053b189ea429229dc46b261114e629c85770a754ebe035926aa75b139c29b53ab8d8218542f753a989ee10829cfd39d273e056a9d3c04702b6000c03c53a586564e1a9d1c01f00363a629d0c43f02ae4e7e9c0884e92ab062c28e8954a73b18b4291843ea7374da4025939991324e5e03c939590fa1efa9c9c64106a3017c226434f869e0e5c1a85391805e4d229c7c04d02ad4e3613a86a6a717003c005816ca713002c0b7531784224c5c03c53878c4a014c109538581f205fc18f821302b64e0e3fe9381913a1f7a18bc06508950c4e18b838f06254dfe2d0937d8b86174a923c06b248d4dee09885ad0a194de61da83af07622b6a9bbc02f00fe004406141758342065c797417182ea004c0b847db8e1e1f6a9bac03903f94dce9b98f2f031a3c929b9c19903023e029b8c0fd02811a3600a80b323d51a2634685e50d114dbe39f859b01564b8c339825126db2324404c8a510114dae0e980fd23d5202e41e880aa6d3188c3245367a1521c7485253658e3a42a29b1c71d0a194d8630c8204a6bf092c56b535d89fe16229adc6910f5b0ae43d64339812202fa199c33906660eaa8e9c7410d22474a9acc8fd11f20d5c47d535787d60d229aac0fd02dd4d4e30884b90d194d463fc80cf04214d3e42b88c510c13c6e06786951e35476e141874123b54d36418889aa197188c31290ca9e07009412581f09d4703f40a34e759d4639d40778f02a69704f418840d38122034a9a4c0910185442688391090d5a441299dc12926754d1e3218226a68b1e542eb449f87ce127a9a1c0d7045e024413849058b42168c21c45d9938624122ebc5d90ada175a9a0c8db105f0e2c41e882ea67f0cb446a881b9176206a99ec615087216b42838400920b24140ed897ca67716b420053398c324a8c0948438a66f4cdc99c81eb11f94ce6482933783ce079452241d78376075a99ad33503ca077c46e533591fa076c4b94ea381d2038475148ed938623b2999c09101814cc60df81bb018113a627486caa65f2134454c8bf11514cb604880d4a6570bd40a053298ee21a82993c22f002d4c961908212a6470f9c204532184ea1a9298fc057087d1b6630181f50db24c763f988ab913a22aa98dc2cd07554c6631f85eea62f1aa43dc47f18fe24c5645f87baa6271aa44495311909622f43dc530f845a0a6a986cd3505ca313a985c73f23a54c2601a8436a60f17bc3a486c70b112ac64c581e115614c1601f8436a60748fc0fa530187b60fe297fc025005a39ea97ec7ef25f722f442552f986422a7a3a8c73f0ea14bde02d8080a5eb03ac0788ea28307063c0c1819b1e4d4bce14d86a48e9f1cfc3a752f18e7e0eec3a852ef8e921b0c2c452ed85ca17e401481f2a5d717dc22f8648a5d30d7c3fc88bd10394b9e74680e31dd54b96379875e819303f40a140c5818a003406452b587b64ad2971c3bf0ce61d52970c3b50b2216dc0f592df8b960ff496ec885110e20e23b0c74707d217143c6877d0c760f242d287610caa052a96bc5c525ad127e11682bd0541126e24d8561093d4b6e3a285ab0dce1d8a96cc59b0cda474a96bc7470f1a4b561f4877e9387079c0f088dc91db270c47681df1299270e0ed81e513854b4e2d7876082971d143af87610d82183c2f74145828a003c0a552d180664b3e30b84138606080a208c413071a1042044c0890016021a966c05b010d4af601f84328f3f005400980d48f3b00243cf879ca553196c24844a38126128c0614feb80d23faa93fc7470e0a1df42bb86caa4db172c3b69251a39621fa909c2bd24253fae29892589eff0fbc3c04eed8c1610c2768c60d0c9d01ce2ab927b0f7901c6024804b008a03ac07680711dd2404c800804300e5)) (q (ReplayFast.packedGroup 6 0x1e47fa93bb01ca018477d47a38096021c31181a127ce146c428884b10fa22f444c87b910d2192497580790aae17c484680190f454d1e84a942b268e41e29fcce05212a068428e93f8a74f0c8c0c492c510624e9a962c6212589521627d8420a907189496353f9810e188c702804b087e212c45e87b900f2000c9d053cb810e188c3e087bf106221f444d87ff042209d49e390a10d2a428c9e4c63b28154d1e9e48067068e4d1a9e4c28b051a4fe2865d42b20f23814043801127924f2c86554818c4a084c4008831258b226c45c92c4a8fb021c232924728de0c64a3e8f9b1062062c9d3c7c10fc24e9aa3fc89b0c9217d4a3b547d9172226c0438319067a429c31092c48f371e6c9f952b3a5d6192484685f5214a0c1495953eba48e0cf4853851f27d551ee00e9479832e01e2a3bd0a50e5642a29ded3bd00f151d631e844ea8e7147421f53678bea4d9aa15d42b1c0951c635890a2a8df0cec923545b8c4a4fbaa2cc5f526d1503e321940ea653195499454538cae16229e1d22f26d14d3632a87570d0547de9a687c0a13f4c5403c4087a786021c228909f0c6e47dca2d909f0e5a429439390a70d7a516431793c3010e1144029851f06561c0445c88310fc251b47a194531c0a017ca025453a13e4f0c31b808708a21184a29546d81f206040ad540583525012a18c52d286151ae31b946988a2112a8fbd1f71f35519e032932ca8cb01a4298844ca8b3427c9e18637010e1144a2c906ea70b014c9c254638b521432a2fc63728b9516e9e1909f0c6e021c228945b28bb017c225545ba8b641bc84493c3010e114484f8e050092517400580691f360c7ca2f90a70c5e147c230944f270a42348528f430c1651862838436a8bf51740058e05213e4f0c31b808708a232fc65e8461211a182c21b84350b52517c293852d0e0e162424585eea8bf4f0c84f808708a25052a27c0490c5e513aa2ed3c3010e1144943909ea8b7427c9e18637010e1144a2cc06b08955156319864ea7874254a2c945b1c0a016477d909f2786515484a5453a8a64232a2dd09508b6021aa2cd095010e114422d84531c0a4234a2bc03501054f0e31993c2a8ab021c229908d213e1144a29c60b0c9d510619092e9264950d600a80dca80b00c4042482791a2209c1c54087810e501402f8e0500ca50d2a0ac637088d501684f8087280a5052a1fc19709f2155aa0ad09500864224a0a805b00ba3e6c964906ea82b422484a80431c0a505483792c91f360184a1a52c98a3a4b22a0ace0500c650d29f2c60728214ec62f686a4a73f148c191939ea59318c49e782ff863e4fda043d09f05fe3814a2880868a270664a20408785fe381484f9405212a42249d892c91f36021c03f8477006242347a1819927ca144c83752c980aa021c03f92c908ee00c48468f43031a1474a1e53b1a11242540bc945308ee42349d881a31e8650fc9f2c639044a0c641a390a70c5a146ca2053b1a12a514c23b908d02f242247cd80550a3a4b249d8862d27c94ec621f884b282a22f485388690e3e4ec42ab52c986320c7c9645453a1123fd4041802f1d3203bc07090791df650e4a1f54518c6e11c4225544fa64a1af4a0cc70128322002a26c715069d512e0d18084a5934b248374513a11a42247a184f72896429c38f90a506260ba449a850f8a1e15bc289544b8c62146c1909440a8933d0ca23c03100fd510627b802b0aae21ac43788bf10fa210445b84210bba1c02982c057260950fe83793e50c62015c28d832127ce5056428887d116e1c0435e9414a87b03e427b815b0aae50ee3f0883110e150de38a8538a86700c4a17cf4303263fd2a16c1871fe94f0628a851b278205caa0bc02701f213dc0e18118a79f4f3c21f54078b5a074aa00c5e50d494fc62bf85790a654f8e1cf829aa51b00ac27b80f90842056c41f8703917a1f7217fd09f0e060bfc31b928d27e2422439690a50c025002946c2ff0c6e1c0c2f8928d0e5a4294300941d21194a368448ff505fe50fc31b87030bb603940788efb20f24a34a1c906f00f21efc43e87ff264a084c85394090e3e113485284690c0242329cec5db258f0c7c10942ffa77e501484a82ff1d324e8c9ce42ffa1124254025870305fe3e6c7fa80f127764b1a17fc5f10bb6147417f843f214e212c38f88bd214a21a42fd86010aae428484684f3007612e421c539d81da4b1e9639078a6a300eca1942ff8bba176c291939d06462144a0b870085eb0bfc17a83aaa58f1c0c2ed92c727c641ba982d3e7279e4c92963c04b00f21ee445e93511df650dc04894408e0750b49468703280d4a360248045287641ba381d42f212a50fc9f880790f7e21f43ff928d214e4c94837943d1d3250bc84a93f1287e01e494690a70f7222f43ee87bf10fa208c31b942d197e32f411292c706320fac1b083f30e063e6c1a093d7058d4a363e0883110e21eec45f8841287e1c7c852928d276a4c12a17d42d27c641bca2094350c6206840258091286e01e400c8003003a50bc7a191d71f355026190831f2812429aa22c84109ee22fc435855aa88703e40ad54419d3203ac7fa543f8c6e0084a00543d81da037c83c943b9df650e614592c6a86f1efc43e87ff27db4fb410853cfa79e2142a1acefb01ca3fd2a19c4b9086912de25b84a70b1150c62938588a85f068431880490a3a) (q (ReplayFast.packedGroup 6 0x3e6c844818d2766429c28f87dca767208432287a300be4ecc923479b810e422483c88210c8a3e6c0c692470632509c85386210a3e1e6aa13c7a300be4ecaa0dd41b0aad4fce01592c4a7bf005405f53cf80be4f0631e844aa6cf19543414821904250bc9e08f9b0f4600c402d882102f201fa957c62326ce4abc9b453c1a85a20829a8c61126a147c61f591f0905b221c416535385b2051a94dc05d281d21b64188800909709d43b2869b0d4e428a410c86d010e425431187a308b220840d481a321123e6c28e843f10a221f43ff884b290641ba425c7a300ba021c84a862308b221b441081a31f36147421f884f113a1f7c4258643044a0c640ae484b8f46021c84a845910da20840d18f9b0a3a188c21f884f113a1f7c0d49089214e0c8c0ae4821a7e6021c84a84590c4620844258f9b0a3a10fc427889d0fbe05749ef90a890972084043909508b21e8c43680310c46016c07e93c1087e212c45e88690aae13cc0a3836924cd42862b7853290434fcc043909508b2188c84488211f3614749e7948290434254043845927e61e8c43680310c4632f402d80fd104241e49b388bd11264baca2c93c7211a429485093530a0e4a6c8f580c8a6cf1fe442594270425208643680fd0f46016c8449095010e11649f99305214e188c4109366a84f10fc18c94258a2a05ca9f9d06f0f460174a23886c865f0cbc1d5539f804e02ac20f48219126225c45e889d1096208421f851502e60c649f9486da12a21b47a1939f214e4ef639290a8a73f021c22c851b27ce212c45e88690aae13e4a3b53658b8e3dfa436d095273e41bc7fa8087211211647a19365214a516417484f9112e2274410886d27794fae1f98362a6cb021c22c930526ca429a9dec36303d6156a9cfd095010e422422c8f430c461e8c02e93eb1f3603e428e939f087e429c427864327794fae84a87a300ba021c22c862324d2429c28d93e710a2212c43e88bd113222dc434864928b24f1c2ac85dd0be2429485085c921521bec38087570eca0c643cb8225043e0f9c2f492130d094efe32a85eea77b22743ef942728d94eee01592eb245e4b129d3c05d00fd49b62dd926ca7474c949a3d3130c914ace00680d6a4d30d1c93450cb8f3a2132702c6b1010d1f760ae87dd0fc132fea1d815a8fbb20c434888b90dfd1efe1128223065e0a1a346c5b10d191e8e702808708ca055e702934720de0124043934720de189495990cb1c0a4ef47a181571f3614a429787a3211a32fc44c887d0f7e4efc9dd47a3810e4efca4841579c0a1e8c9a3906f010e1894a1590790316524484681570c924f1c2fa90a1214a4d4c9d193a700f1055e70290cb031614544498899117a21f43ee87bf00f2000c0ab53bd9c0a432c3d1851528f61f044188871287e51da9d3c7bf10fa1ffc9d28721214d4d1e95987a321961454a3e8e04a58b17dc9d452b3a196145470280870c8e42542408623009610fc428884b10fa22f444c87b928b251ec8528f4326d24bac2f8908d007e51823d1d42b20f238143d18043009201148378efb051601c40698e988f4742243d18e050342021c86592b3258a14a4298852f214e1884a48908d197e226443e87bf277532fe01f8087197e32f432493c70be217d485090a50a0e10e494d9424a58b42243d18087219638147cd93a7214e4b14221806b20de502438a8a9ea58b432c04390890f4638147cd93a7214e1904a159079258a4d9c30f8625214641bc14682270e321a9a962c0871c0a3e6c0d08893113222f443e87f90f7e520c03c948720dd4ace84487a31c0a021c86585151e8651ec3e087bf106221f43ff92b30a62429c99292c520de0c6492352b3a1961454702908903423d0ca3d87b9117a1f747cd80f902ad1e8e3d18e04a1973814043934721964ef4853862127d6069407e948900d251bc955906f0632012410988011062226c9595489810e4ef48538647212a1204a3fc51b155d4fae9de90a721964d1c7028f4327d64254a37906f009238149de90a71e86021c310934728f61f04418947ea6a74d4c3ab90a8a7d7012c9f3931128f54ef68659347067e4ef47a181a502e14ef69a390cb1c0a021c9de90950c8201a43909299214a41bc2fa86252797012432491f728f54ef60cb801d010e4e6c2fa93eaa19738140438f9b008e4f2c83790cb214e147c1959480a1973e6c702818b268e011c9e5906f291201e49d18019010e18949b38895117e21048658f9b24b2021c32393bca913021c31287c10f7e20c443e889b0ffe19249d285f5214e4fae39090a4a79738140c59347010e191c9f593bda12a120428e8aaea68f3814043908903424d1ca458069279641bc312804929124ef485354899c0a01240438625034250ac83c9325064220043fc8831117a226c3dc881d278e01e41b0948921414ef69b3889910fa1efc9de549180424e64975529f997e32f4279929f05d24b2c852548fa5de1624a46c10509e14d4e1309352a917381484481a1010e50ac83c8f9b008e4f2c837831f29064f643fc90a1117a1ee440e807906c252269d183f304c20b1a9d3c51f274d521e9d1942b20f238147fa80e51df64fe614580d2a7974d1c92ac06b24a94d7608085888a0b14149ae5367810e4d9c32453479c0a42243d1c1a1010e191c84a848100964fe47cd87a3214e4d1c83793cb2777) (ReplayFast.packedGroup 6 0x18cca05548b8aee142aa44c72f0bad521e27b81810aad520e13a82c0a9030b641bc547d84ea08e4160547787da0eaaa38c407058d51b693d884ea7eb4f9c28d93f4a8d3488c38d54658b4a1d6aa30c05329055116a22883ca8b70cac28f9382a8b303fc1a9544f8b42142aa24c5a10b1150fe38e9084a87b17dc324543b8b4612eaa1cc89326d150ce2fb8e04a85f492444a92eaa85b0c640b9542b82560422a13c5f50c91507e3008420a837054421f54178a3e420aa04c035280f182c21a53f7878e10027cec51b1f394fd6427927b0ab14fce1698108a7d316c40e953d18a1615fc25e53bd8af2174a9ddc05d2431426e28e851f21354ece21a84330c2a14329d1c2b723854e8602e8082a73b141c8f1539b80be112295dc05f25754dbe31c864ea6d7123404c4cb9997232ec2c44009a7020022908c3eb24214ce618f83211f394cae303864ea62f016c0b752ff809e516a16ec625042108f611e82dd0f854b9639d86c10e714b8e3088434a5b318cc327878924414b5602d8082a5a74884a2a52c98f2a104294fc7890bad4a6618c871aa4d7169c0e952698aee143290cc28d0c7e088a909c645089914be02b852ea41b01549d0520380924c5a8fac45d273547ce0dd936aa3d71cfc96c51e9837647aa8dcc3bd2371479e31293a2a3770124a2051ad8326505a4aac45b12a942a602b92c8a14f0efc9b748d180824ce2462c74b235922f61df91f4917700bc03f48b580b201fa453c45928b12296190944e913b01249f7489180a64e7217fc05705fd223e07f932a910f1cfc97148858e8a4b923b0c76125ad21f62d49218838f06dc0e3487b8b6248320e4c1b70391072e0db81ca838b06dc0e2487786ae47a23b4c7410ed11dbe3a0876e8ed71d043b547678e821d9a43ac73f23e51d4e39f87528eab1cfc3aa476d8e821db241ec45f27e51e8641e87a08fdb20f43f647cf907a1f3a42dc887110920c6443885a8f5320c43d44825906220923e0c8310f811e9643e87a490df21f4437485190fa2142047c8a5011d216645288588f9722943e548179176205a3e8c8c50fa11f0e46287c290af231442b47d391a21f4a07dc8d101f521ce44e88b48f3322f43cc46bf914e1afa2f0c8910bc120ae44785e08ad721ec2b5482990ee15aa3e9c8730ad51f4643a856a871720ac1c547c390520e2a07dc7d101f51e863e980fa811f1f0c04740098f4200223ccc79900111e963d280088f531ea400450a58376501a84ac05727ed423622d941e89d31d242744f038bfe3c0a844c02925fd41be3a292d29feb0f9c9094f438e8e4b5277dc06725313a6631c8ed0997b06ec8dd4109837a0422365c7490d951de63a387788efb1d1c3be477f8e8e1dfa0e8c1bb03a1074e0dd81d283b306ec0ec46618e9619823afc7450ebd1d763a2875c8eb71d143ad47638e8a1d8a459c3c123cd226e033926890431904a32480180ce4fd23fcc06328711f7e03588b28f4716bc901452f88b24fdc70288010be220c421b887109e6156a139c4af0869036e2738532810f14bc84a882100ae41bc13987a3010e014477d805b1136036a3eec2d926e114be29781790f4609cc02d943300fd14be3ee87a304e6016c93587dd0a5e32f4844452f84e61f743d1805b010e41bc31293b30ff241bc3ee87a304e6016c2249409010e1f7c13987a303463d0c3ee805b0892058422585e30a5e00d429d8435002e123494f47f9a0de1f743d1827300b61124a0480870896178c28a8feb214e1894992948110021fe422f8831117a423443888b9103a14ec38086ff06c213cc35e876507e6155485290a90b924b3265ec7a304e6069c02d8cbd010e0214a028035005e3d0c8468e9909ee3fd422f81c312a6501c47453b3810a00d4018908d1e864e4e22f93ba8fbf423422f87dea59b1b9c3cb50a3834e4b323eec7a30fba09cc45fc05b006221060d1807e8fbb1e8c3ee906f0c8a021c235908d08a209cc02d8f4309ee4fcc42088bf10d6506a83cc6c10e351f763d1846b211a11443ee87a3006209cc3ef8f9b80b601fa3eec0870c4a1e8c235908d08a21f72702c625268e084a425c0fd27a11f7e043862504e61e8c0d187dda7763d0a139cf9b04e6015484a87a30fbe013477d86450f3641e402e8e0527d2088a3cdc05d0516088a139c7dd0f461f7c02e88210f361914a34426d84da0e4413947dd810e3e6c3ee804d1df61f7c3d1805d00aa4254322889b04451f767cd942d1f361e8c3ef929b214e147c41092470632017442587dd08a211ac846943d2891226e145829728e241e2425c7df0f462084923831900ba191494d90a71f36147c04381a91e86428c84687e188d6112a3efcf9b285a4e4c7cd906f00a6021c312889b214e147c0ae87df0fc2227441887fd1172085442586fea7273e6c837832b214e226e9de889aa70f4ed491b855a90f3017c227482d8ad60e2c4168878a707014ca369383270d4b1622f92c4a51b190422547dd90421f743d1805f010e50140428f43006a4234851c5f708be4a3244dcf9b20de014c410808721121e6c18f8451270e1ff444e87df031a05743eec7dd0f451e6e7cd88210f46021c844818d0f3641bc312831f270e2004418887111364bac324908d0be211ac29d84f30aae1f7628a851f2726429a3cdc79b104219143d1805f04460a3485192470632)))) (q (q (ReplayFast.packedGroup 6 0xa3c8d280091cc218e43fc8f210f3601e43de926f099a45e423692471d32193c18c90b10c120d7c17391a68f3718e422894511d32193c8bc90b10be2182492391a706320b9c0f984b1a5620d7a147c0091cc2012402290db0ff23c820e6d1952a26002473084b1039a006401d8039006e45648588f7509ee18149a993a90472212416387c106ee01e448a804b08da45e20e6d1950962544c0e68f75051e2454239915909ee2464396850e8963002473094fd08c2541a147c0091cc20ddc16284b1051e543a258c377058e097c48991950962002473081cd1eea0074a8982c5058e08e412d82550f3642c47f0880121b60a940249505266601e42d3845109bd244e0048e61039a3dd400e91952a260ddc16282c70472096c12a90b10f363f8440090db054a10040249505266601e4257846122b11e6e12d90b104720024730801d2a2603e439691a70c0613e417581f10f36047219cc4f726a50736a8483392a260b1c47980091cc2096c858801f237a08e40e6951303aa06947f080470e5a469c30181f10fea4e5403c845108c24af48ac4339a0be544c8d280091cc20ce40d28fe1008e244c11c825b2162007c3968377234e0b14301827503e203943f78f210d521fe486d93b98c560842489c377058d223e2289352867300247308d9b1b32237c44780e503be3c8448993b90672100c9ea5513801239840ce905eaa230024730801f0ffe4e5403c845128a254448bc545180123984a28845700764562a88c0091cc218dc18b950fa9e23c82a86c00903423982a85c34f063e2a7aa84c407235554160048e61003e1eec94781f10c065412a83c60b22b1541639691a6aa0703ac82f550188da0c5aa7fc1a122655216a4291a6a9fb11440048e6108b645e4a7dc6370c9d53e603391aca9ef0c040cb8f748f7f0024730818902fa44cc1808f74850f53dc3df85e3040608041798253050e0eac19a821ea9ef096417e81fca9eb11b432754f388d210d2a78c0e520bd51460048e6108a2115ca2854ef84b65352a76c4cd1e4153ae02c809127d953a6012824503e1539e01582e503e54b1e02992c6a9cb185c10154d1805a1154a6881f2a9c70b341f5834ca9c315b429b54df8bc6112aa6ec1610211536e02d94d9834e0212a6bc03300ba46b2a6ac60d0401534e1ba8736a6274fbc98992eaa9a34a3c44a9368a99f15dc2e954cd805a18149d482e5298721243d581f2a96f064c82f548389ee091422f9352a54f0b9497692b106c5002600492a6a8a346548ac860b04e54a9e9538f208fab1ac488a400980121f529a9c60503e248fc210400980124454077905ea54f002488a80e920bd46b631c860d149b0894111820323e208020adc18720bd028630c8202801346b486d93bb234a02847908009254d023601a84750105013630c8200801346b486d805d00123b140179483010500268d690db248e0c6402e8a4d1eea0284790808d004646542379213011214540bc81671fc2013407c800902b546b6a28919f298646b2906c25b040146b68d6805b014252dc79051ada8a2467c7f091ad149a3dd40c080f926a618c428e920ca9970604a64d4730a3a4ab6956884ea19703e404680232195531e02d81a700fd520e2379194a197432ca3954518c4a4d4c0508f21149a3dd4a4190b100664e4c8ac86190402096ca2854838c4a013c01485f9298e0a2411c864911261aa4a418210a98f189491a54bf806607f2a5cd2ed0bf248d29a9c45126a6467c22c845f22f24564a2bc05f28ad4d4e22880a11e424d4c8ac845322f2017ca5bc083005e514676280e120bd4d4e22880a11e42182ca62945500be4694953c4cd22f129360188a4d1fc2210602d8840949b417c0a68031232a4d4c8bc85390a3a29348cf847927420224a5b90da949b4d4c8bc851d029a14e48ca818708b2188ca39920d109a213c001924924f6293423a91590bee107c24992a6a6a74654018805f297146b68bc881980be51423ead3531d891e9e24984d88f371f643f940a180b2531c7ba879b233e1fe486d94c522b200ac27b8819001a00cc01790b11d8a1814a64808902f2028489982e503e61fcc3ec94bf023d028630284f70056428c7f0905f01f2014c8d687d50f4e1f643cc87f5108a07c40508422a99301642288471084252f48bc481980b2020c2288818a98b00d423b80828f371e6ca638f7500b24e4c8ac8035298a020aa63c0590062020c228881922b2531623a91949033016440c919f0106530e23c9194a96f52dca60c355069e0c7c552479b8c3a18943cd90da9033465440c917900b252e62378082903322d431194b925f651cc40c8fe0a97f070c82f54bda7da20faa5dc12f079a16c420054b98bee50e2a5bc1a922654d4e02c932c9033068c9c98f7487bf00b421081f309e64d4a196c7bb0f724a3c35481f303e2084410983b705c208ac1ef87c310320cb2262c04928f512fe25f8571098950b635493ed212a0054a1653ed8c62015c35493ec844f0a5c31f82269f3b14747ce547380aa51caa5ac6dd0bdd52ce35e93b50e0221cc42254b186d61022a57c3e5081552b6166830ca957190c11154a985aa13a2a53c2350bdd52961e1830ea947183c39d54a18212005aa4fc51f0e01527637786ed0871526e2838438a93317a434154978e46175aa4ad09b1f31524e3778508a923) (q (ReplayFast.packedGroup 6 0x8ec194832502a60e2c3ce8489011d42c603091d69fc318c41084f7581fe0b5a113c063044d3c8613a8ec580c250d40bb4e61852e03726cdc1a1122701c403c41cd850620441c54073806e030a004c1cd1e42244c3df8d9b0012398403990b1003e48ec86d8049232a4f54233919f22b219747ba8fe104ea0a4c16e91150ff603b4924928f1d8a00dca8a4fe19e42244c03280091cc2035c04892b09227244c0048e6100e642c400f91330fde07c411c81cd1fc23c82899d179039a3c8491d90db0c62002473080490d5254b2489c073216217e48cf86031225427e2e2877c9fc30ae488a82930581366e79081cd0012398422887bf08b645e23dfc065278101ce0e680091cc21efc0398451278245e422e919f02b718cc768407380e63dd4a8391a7001239840e68f212476436c024815b22f21efc9e08d9b233e17d4312803d0c92225492493fd22b2186410183010e6d366e01e80091cc211a4a81915922661f5601081a10533427c9da40738f7e056c8bc81cd0c7a3c8422785150012398491d90db0092007414c9159296e01e427b80728cbb0074a3d931525890a663df815b22f207349e084672329056e3df81cd1e4248ec86d8d9b1b32056c8cf860d25663dd497482990cba3f84a5e82f306060bf48d387d504024c9c1d5833706ea05b23eac0091cc20074790800d00821f548ac54bda5d2002473092b31eea00740ad919f0c1a1efc0e68f212476436c101800d0082456439691a70fab52f4a0f465d801239849598f75003a0734790923b21b618c4024865c85334ba40048e6125663dd400e815b233e18340e686331e4248ec86d86310f7e01246cd8d99001e080c179830305fa0a647f0865d82fa1f5403c4299802a041436585ef0cba0eac14c80dca5d3002473092b31eea00740e68f212476436c31887bf226606549018275286a0734790923b21b618c40048e6100924acc7ba801d2266065403c87b925f610fc28a86a9212a0c6497487bf036605caa0fc4fb283d4ace0ad919f039a1efc0048e611e4248ec86d8049007a540c89992e901fa4acc3dc950d29ee01e2959c0fd039a3c8491d90db0c62002473080490d524bec84a843f0632477e28a817682b70024730815b23be4acc7ba803d2a0e0c048d382030bea545a959d1df02b60734790923b21b618c40048e610092007403c87bb0f721aa4108827525660c0c8d394858bea47d2959c0091cc2007492494850f7e3c849598202a3bf056c0e68f212476436c31887bf0012398402492e929fe3dd400e807924061ee413a86a925f6425421f83190a2a477c06e8f20a9ff1efc79080091cc2541c07e91a70bea47d4a7bc0210036456476280912545056e0048e6129fe002473094f702f2056c7f095050f7e002473081cd1e4248ec86d8049007a03f410185f1255d545e30c9159004247d23d8c7b110511efe0e68f212476436c03291790c620024730804900c23f843df919f08ba545c3ff952d842254ae13a80d8aa2f2144a3952e9839a3c8491d90db1fc242a489947bf839a3c8491d90db00ca45e40308fe10016183410182d90f7e545c89982ff063e4ba2a8bc00b0c1a3c840308fe104061efc790806100ca0dd4a8b523b80c648eaa94d3951132549e3128648a71b4e3410855258c4a4baaa91c31f13c95486413880304a14c869908210a76317ac9d8551f803a11849d4551d80720802a0ec60b283946ae30c91aaaa371fc40f95519807a540a1efc60507bd545e8bc8fe10a72147448d46c58d8a0b5a9ffc03727fd293630c8041149952162f886190c2e52148ac5507807a185c1858202a9e300ec21954ed8bf253a2954c619008210e282fc09325513c8682f8f20a8f3008403c54678c3e19220e6c0091cc2073495851ab808210da3eac7b9029f4beca39409f808e006c44a889311324a3c97d9395051210fc03c814f013e1e720e6c1cd233e002473084650fa946969ca93dc8fab1f548bc905f28ce3c8282fc00929e23982468c46704e51f563ea8019007600e401b915921623dd40048e61009623449ca947891a307348cf91a523561ac488a85f70fea539c1449133047251c23ead1a529da46940e6919f0c3e0024730809120be4654a8b87d5003e008400e90b122b23dd4257933311a20184a8347d5a0be545c04887d4aa1f17dca8747d58012398402591a5039a467c30f819d28e601e47f087b900c2035c9f690db05161f52a8bd19500123984025885310a21f0444c9517033a01e2a8bc1cd233e0024730801f0042007485891591eea186425784390a0e229c8d341cd801239840e6911501e2417aa8ac605083e07c424982392691544e305847304e5544602091aca73b00fc9ce4273807609caa87c421083e16542719509893a21644145507a8e63f82a79c60b29e54ede31593b6aa0b52dc7ba55038c1a54061808202a9fb01ac94e534385ce4d0aa77c069250d5146302841ea7ab18dca8053438c0607ca0e6c0091cc20734958d5031d89244e8d58729234d1e6e239864e851f122c330425f859a0d320e6c0091cc2073400c801f29de42c20e6d513051e46940048e610f36436c31581cd0f7201e4228945122f218dc18b864f1e42183413f90b12a2208420e6d1a50c560734899828f0d524b1c1088fe104ea09fc1608f2104b6097c03093428f37073489991952a26) (ReplayFast.packedGroup 6 0x342e34486e70a1930eeb198c3b1a162f24b1a8cfb006a2e3cb23845108b61194b185647806a2e3c01f8c35032e010465780192c83591c781563598762f2468596330b0e06ec2ba8583082a12642619635049632bc01e8c350a1613dc05389ceac6358c468356358aea161c20a84c318762f246858393074a09bcb205631a50e33fa61dcc3b17c2038ca21d22d182d312e022865c987758cc1c983a504de161c2ba858318965924a21964b006a00c4261850b187658c46a184792c6958c6124849915e213dc071922d17e530ee2c18575006a00c428585870986510c124964d09322bc427b9631278230eab26c03509b2350ab25d6492c660e4c1d2826f288606fc07180d516ed58c62c38575082a114c2618aeaa8872dcc01a8033006258c43598bdd28861ca45f75443977a2f145e883930aea0e842c18be9062a1444a21564981da58bab23c7f5272a244ab22cc0d1cc2336ab21c45b1ab158fe0df8e60a88713ec1758ad69a9f0cec9c54c4bac660e4c1d2826f2c7e1abc6254c99808e05f4a214c4bac622f942c381bb0aea260c64c8c4b007e130cb208d4e993332645f2564189322802b1fd63307260e941378587037a06ec2ba81bf254600f426186af1a9e2f9462584990492266464cc1c3193158c6b1f963117c158fe1228249198958f6b1e827b04ee33a2b1ec5870afa15d42c18bff04f2306ab1dc1bf01b958e606e8c02a5e70e941cd92f2ac6f1ca43be56358d66351ab19c1bd037e005ab18c247178958be0df80e701aa2eea442c5ab079e2212956c51b255a4f9a526c64500d62932b06c1eb2c1958b618181feac5702b40e456298c22183c28456278e96196c2c455378b2654dab12d22b006e57aab11c30b0409588611982a08de3163cacc46e38dc61bc42f751db8456033c8ed561f890611f431b844eac3b164c0f09610a3b70aac1f1869b23b5586e2dc96198b260784b089617a48a172ab0ac0b903b1584e2bf85790a6d58461de80a70391583e2dd8a48ac1b07844b9560b89ba12fab04c5ad0f1e1b9cb03c3d50ebd567e2d9959eabd716ccaf55605825e0c4aafec3b1055257f2b01c60f0d0a17b437a42058c2e0812af6c5b32bd958061f782a38e1a171c3be429f85460e6414f55ff82624292ae0c3cd2b8157f611582508fa7138c3e955c58e325712afdc1310a1557e633782b72b2157de0b281b0abeb0adc3389590abe717143c495f187de1dfaaf7c5a723dd57b609795eb87aa1002af4c3d5245612cc83755e7a37e1daaadec5a52b7957963218220abc708ac15590a6abc313bc08455df882257761f382c0abb70ddcaecc7910819575e0188082abab0f9c1e395d386ee1e5420655d186ee5692ae7c3c92495573615392c8ab971e542ea55c98ade14daae3c3c306e21032ae2c1670699570e1f487870819570609781d0ab7f19b444f48138506204c26855538216554aadec793249556ee2cd8754aa4308aca9055b9820256de36384f0ab6b0cec0339266ab670ab4aa655b1904e200c12755af86e61032ad6c067043d56ae387877cab531684a5e55a787c2558aad2c3c7081920364068282ab4719c4acc55a184560ab4128559f87aa492aacec5c50f121752443c59b110d201e1ea81d487130ec41c4883507f20e0c1c0825105de205c4034389900a20541c4559b8e4a14e2accc4850939565e2e285d4871309441c482eeab2b1e3ca8b55938c1e5042ac8c3dd2b1f1a442e0889eab1b472cab147a5842e4d5a2f0c7a50bc1562e1ee876aaac71704ab154b187ca52c2964c377259156261dd86d10ea5550e44f86b70aca550c450554b878a5564aa55587835a00bc96a5585887614caac1c2cd062155d63739574ab03130425e957f8c2210daabec7cd0ea555ee1659572aaf31edc3aa55778d22227aabac3d30f1e16943af55738da2489aab8c1370a1955be2d3956e8f0b17143c285d4aadf32f420080370162048400b52278776489c3a9556d8c2a10d2ab5c63f044155a62d38400aacf17142e9556589d60422ab1c6910ed955868e78752aabf09a4aaec6130405556e1f4878b078a0ddc2065559a45616cc130924aaaaf228c35c5505878a0af4a82555589ce14d2aa9c6cd062155462d294bcaa9f1214268554d8d26227a958c5e72561552e1bb8410aa9313642eb554787d21e2c207554580d2499a44fc89f0ed9550e42b849ca8d318eca34554187ca0db4204553fa6da093aa9ec3e506da1032a9dc641088d54e634d876caa6f043c0e35227a44e0bbaa9ac76d10c61342a99c4e70a1154c61cc826aaa5b1e54a96552f827a1002a96c3730821545e374875eaa1b1b9c3af550587ce103a9fbc5a727ed540e37c876aa9ff1e54a1a54f7902e0bbaa5ec5c30ba952de08b81caa86b16842ea481390262192974c64128b920c641888caa58b232442c849ca5771424959c03f25c54ac62f68682a48300f40fe51d786da4b228d3c60d03fd467e2d39240a32b169c0eb517980d211221b5c3e506d610328acc3eb065e0a928abc04908b618c403c9311087d44ce30294e8a22b13dc2ad927b005621149d450db83464d52244c19909ee00ac91c842087171834194c03304010c9623892ba84874d0c17384b0847718243059156839f00b49a1923f2769054e01b81490376073c2c4408f8f761ee494786a925f607c484a843f0486))) (q (ReplayFast.packedGroup 6 0x9a40438245002e06ec0188c3f18d3070c4c14bcd85ce29b25c9d22d05352c1e36e875e92ab1b7436546d984d21a22113c22718d1144e31b941c844f089c1968d1712aa0cb461d83a50726181c36c8269179a2dcc58394f517362eac31481bf037a4a8c5cb8027074a0e6c2668b772c760a7411283190a2633cc5d945138c9e114428d94b3175e1cb4a838b930a262dea583cbab037e06f495183a5073618e431b86352c662e2c14e803d04f22dec5d98b9b172e15f42ba85830a66142c27b851b160d2ffe2668bfe9ad74b748da4d3b853a58ea685c01b00422f4236ccc3b1a162f3436c4d0b8c0e15d42c184ad08e64acc6858430950b13349448b9a8db30cb44aa8c3b0c0e2dcc36c86850bd20e941cd8a85245a34de1508222950b0e941cd829d2c76038c5bb46d9972e2eac30383a5073615d42c186d91a6e2e2c14e82791a7658b4a8c8baf16f6144427d8a849a772edc3ab83930742469cb19803d062134de1c983a10c72469cb1982250dd200f4698c36906211b665d58d3b0c0e2e1c69b8d3109261a1c3288605048a1d340138393074244cc3f78d9b17262edc3ab8d6b175e0c3c44582e70c521b645cd841708da2b4a6cdc57d0b06503c77d8bb316fe14dc28f8a769ad71d5c5d786bd0e462eca69dcb87048a2eac1d2839b17160a7413c89f69a6f2e1c30e86390c6e2e2c5cd827900ae44cc8f082109a631814a748605004e1fd442380e3083e2ddc9ea84531735255661d865512aa34c430386850c660e4c2be839b0aea1a843c1875f0e3e1df2698c227065a345e5ee80ed1745275601e962292ab089c19689d512aa03b45ee4c1f8a2a1b024aac633187619542be839b183e25542c1863307260e941348c3b0c2619541d087290d9617ba60fcc3b0caa0e4c1d282690c2618cca1149d5844e30ec32a8393074a09a43098c1f037e06f495185750b062e5c5d1863325122e6c00b85ef007a07dc5bd850b09ee345c5c5805719e62e6c0dd857d0b062ecc29989d49a2f2e6c0dd857d0b06089491d870916ee2ecc299805113ab146c9568b27021e2752679c723176d307e0df81bd254611449e088eb1736114c5cb48eb88c2116c69f422798760e940de8393037e089c60f8c6919de4a8c13488ea99df11449e08465173611545cb4c69973e31a41964c1f844e119460f40dd874a0e6c0df80dd24ea0c5a640d395113250f2475c61111d531a60768bd8983f2eac358832c981b1ac45d54bed88120fd40e1898897d318ec99449558efa1a82113c32d037a06fc1138bcd16e62e5c9518b8729da1ac49478bab112a06fc0de92a3170e17e49b48b9b12aa2e7a5e6d64906592efe01f937092ab119c9e048eb895a5042113c32d044e30ea360c04b087d089e11387bb272a492444c86c125d5089e679802111d617dc5df9249112a1ac4975965126d218743128bcd12aa2f546b28d6b19b6037c19e8227181925560df895519de368c5f68e6101be307a4aacfeb17d24ca45f2895518d12fa6638895517dd2f366988d37265234ea5dfc0210bee20f421093b509e62efc5e68913033a32025dfc0ed03762ef45f48305028a05e40d28079008e2efa689c1bd037600f40a14cf391d62dcc5c98cf30c4218945d9940f171533ce01385f7037a06ec3249393112a2dec924928f08424ed489984f3175e2e1c182803d029123ae2fb81bd037623ac3249393112a2264924928f272a33cc5b98b7b004e44cc21093b5170e13cc5d7803d12b70c2c0a448eb8c3a187c3108d130f76256c67988ea9a2749243604cf380420684489962e92b72eac5f280211b351b0631286210c3e18742fb86c1175623ae5d99329176d1b0601093fd083e124c3608d9f1b564ca46d746c18c1e1b046d1934d1b651b0630786c10e3a369c679865526310cb661d8bc92c6e341c1968cf711d62e3c00d84650342244c3dd939524924a3c44c895a98b3188c975495b92b633ec2fb93b525d65944689861d0c3e345c30786c1277e343a4adc1bd037e593c00b48eb865a256c1c9839b18fa1024475495bac6e341c61d89e908be596cb3048eb83764cd40de81bf00fa005a196d63311d658dc6838bc90afa160c1968cd3281e345cb2b8c590a6e256c2288459242633fa4add65312b65942b2bc1bd0afa160c19d817728de14ca196d653003205e41aa8b71179206d4312965918b2069c0d28b8f186a119402489130cba4e5467d8899008259441968cae91d758dc68381bd11d605b418c833b067e334c68b96332cba594c7029651009222545c792492cad23ae4759632acc3114422f8cfb1a06597e308964c91d73164b1b8d07179223ac6699659acb25976232845f171e596e01a8cfaacb31894b298bc90c92256e00c8895113249249ca9657171e25560c5891291d723ac67f86450afa160ca078537089d23ae62c8d07037615f42c1843b0c46116428e94730a6a21349249657171e062c4aa88eb08fe10a4054895aacaf00d40188cfb107a30d2b2ac5e90d0d594e2fb85f919f6010465756518c421922b27c041007e32bc9768c34ac9b12b421a564b809658e60d08078ac6f30ec68186070afa0e6c1d085832c72193c2368cff245a592c32a86a10bde1c14b1b86caac97300c2668d0eac8f11e43275639874a0e6c0df86330c7218dc687829d19fe1334b1c563586422a2ab18c51b22ad) (q (ReplayFast.packedGroup 6 0x2fd668781bd0f76213403c80e701e205e46448623087e1454916816f17e605f45fa4d0f837e012c02480452c89132e0dd80c4836b33fc025809f037606fc6d1809f036a132a5b8c7ab051106d63118b71013606d40dd803b0072594c67d8caf1a1e031411c82890fde1fd497d8847087e107c24285bd2a1d343e04f84b31a05131e113809f1b2a33fc687804b0996006426344cb9852340a263c62316e2026c04f81b5037600ec01c8cfb195e340c25980c504720a243f787f525f6211c21f84cb098e543a6cac09f0b0e15f42ba858301ce1ac460d8d791b2a30a26d7d3311b5712cc25c8d429b470064010801f19f632bc25c8d9984ce031a6cac00b245936162be839b0742160c36587570ef935d62fb841e913b18c444e4d6188ce352a6a3c4611a8d357692b87549a9712b49494d3f86d20dd40b84c678072319a68ec72f1a3934ae020925c9a2709748d34ce584c212cc0624cc58c7e502a64ac1670359319e30982670401311e60884cd1af130a62599330982f0dbc1124bf98e4214da5f0c03324b92f662388532974f101c2ea47dd8c0e53ea209c63b0d49027e6148d750fba2e9c2378d6108f2361404f8d4b082633143028451278630a46ba87dd174e11bc6b084791b0a027c6a58413198a18140168451037a06ec21093a909e6311c018814905b253423eec7dd1ac2012c04f8d4b082633140168c2908a22f84633818b00f230a403787dd013e11fc6b08d4b08a21eec3dc924925f64ff48468bd897c32f8460b806124592f860728c9492b74c54a3d47dd813e352c2098cc5005a30a422887dd12b601e40ce8c9492b7256c6238413198a35d4614846d1b0a01bc04f8d4b0c0a00b422881bb0f764e54924928f11324ff421081f32ca2365427982d91b3205147f587210361256e6ba8c2908da361404f8d4b08a219743eec043008a510a209c41300662e9c01c8bf917c1104e3ee9507185211442098d851aea11b46b08479174e012c3ee8c47032e027c6a584f70e3e4ab400447dd9aea30a42098d8508f22e9c2368d61013e352c306845107260e846ca93fd107e4bec8468d990fba080c39383108fbb30a46ba846d1ac211e45d38451013e352c6ca93fd10921f0402580212a3258e46954413813e30a40de85750b0606fc2098ba70fba14244ad8d13199301ec00b495b9aea30a42098ba7013e352c2378d610c4617dc22881bd037e311c01593a9107e4beca398c6700b6005a3eecc291aea104c5d3846f1ac2188c04f8d4b2a0e4e4c6234413813e352c2fb8c2908a206f40dd81bf0042104c6b08017008601a432e8c67188e062c03c87bb249210849fe84f312b63652209c09f00de191c614843b08fd027e6ba8d3f1aea30a423a8ba70fba311c0cb809f198a186402081bf037a4a8c00d84671ac2012c2398d850c46114403c87b9272a1aa497d88990d8251cc453851518ce36540338ce5212a0c6420981b302e11f7604f8cc5008235d46148475174e006c2338d61009611cc6c28451037a06ec3ee8079272a22644538d95190b141c4ad47dd808235d46148475174e06f40dd8179034205041808d2a813f35d46148475174e006c6428c47007e35d46148475174e006c6428c4708e636142fc84671ac2188c22881bb199236544538895013e47d49478c6702f21f740f94cc9990a311c6ba8c2908ea2e9c2398d850bf2119c6b081bd0376141c0a1817923e932166ba8c2908ea2e9c2398d850bf2119c6b08c3b832e47d2614cc2913d230ec60b806500b2332261dcc851a9635d461d8be101c2325269fcc3b17c133266b0845b174d32164f48c8508c22e9a642cc2900be114c6b04c29985236146428d4b1983117c4f44c85837a06fc00b8035174e32145f0922d01be305a642cc291b0a35d461d8d4b2c6600bc5d3846313d131a68f081f0987700ec2579330985b0e941c981bb037e0304062803904d530a66ba92891ac227a422d8ba7298a114c6a54bf981d632525f2c2a505812f76017808297b3365438f8d9897ab06f40df806b002d2f26180850c9783167c1e087548fef01ac3fb4bbb901220da0a5d329029529f61a4831f14f92e0e31e940a96e7062c28e9156844f089c06e8b73179203ac0708b8f00b2300a5b9c0f101de03a45b980591775089e06e8c7d1782038c0768bf900b22e0a06ecc3b044e2f645de80dc97a300b43028da322652f165e8845f17892f4669f84591a8d2f162298d5c977b184401a84752c99037611381bb2c6600cc0188be501ba2f14616832d838625a206ec2272c660e4c1d2803304d2277c018832d01ba09145de40dd97ca0e4c1d282272c6600cc134803117ba0cb40dd8c2917a231a403e89e908aa2f549e080dd01d22eea634cbd10aea160c285819309ee2462614c24518d12f961139633006200645ee832d17ca2f04642948318512f960198c7497bb2f945ee8227037a06fc6488cc10386310c018801699832f945ee8227065a0e940de8393037606fc00b803304d23304122898297cb2f64113832d18760e941c9857d0736181c23c864f0c6618e431a9633053a1e04019963b04d258f45448a6b0d222f941228cc89b4f1e442074da3a47e107a6cfc6392655366e0b38d3b8e2a0d3268bc7830ebd33ce1d2839b1a752f6611381bd037e32345ec8033002d2f665ec8227065a0e940de8393037e) (ReplayFast.packedGroup 6 0x71caa988b2996b0f3c09b86f3062132462df950298eb17141f6877c976716745d94c4b83163ec2623c6ef0a1930a61e8956e98371c3c1a64769a3961db43b48567064e209a608d2510ed5303624285950ad5300e2b6857717ff1bbcab84bfb8dd21d725f9c59f03912f16340906e976702a40e44baf8e16508225ac4a5096a16225d5c0210bee47d431185f726d2008444a889324924bec21085430d811b1600f85f923e9047627c82eb023903fe07f86c485bb012416e4ba388de2f721efd249251e0f7a5cdc03f29352e5e23b945e972700b430284209717016c07e81a302e52e1e032922c96ff18f43504b7b85d607ca5bbc27f054a283a542c00b089528662128482898f08e414444138d421c34a9d41b5863e38120a5c4ad0d05031e0a581b5173e2f140a581b5044e027c1d281bb073612cc063841305360a842638ba314322e6c5ea8bfb003200dc01c8b9719de2dec5c380c509ee08e49a94a19829606d42638ba3018e089c21d84592c6600ec23f89e8898f027c5e283a50736104c1508655018e052c0da822709660ea42c381bd0afa160c3038c672a264a249f28683170e2e5c5cd8239005a114c9a984f309ea13dc5d78b7b0dd2054a209c0c7178a052c0da809f0826131c31c940b16ee2a145d544c7829606d45c78ba3181a104c662809e8827031c0a581b5178a2ddc5c7809f171609dc027841317363f843ff8851098e2e8c22c84cd27ce2eac9e48bb2898f052c0da809f018e2f145bb841317361334a488baa88272e3c5c98bab0d62131c5d140c7829606d4113809f09662f145c783a503760e6c0df800b0086031c11c8267170e104c2289351172e114c22f815717362e8c3f78bd50d522e2c14d93b7188e2eaa209c1b50296027c0058bc516ee2e3c1d2839b17e6104c5cd8bd505362782209c14b036a2f141d2857d0736160c21d84130536019c5bf85350a3a27ba209c09f029606d45c78bc516ee2fcc0218a1900ce2e2c2668fe117561ffc32a885108264f9c5d94a19887615f42c18b7f0a6a147450c4bf384ea09ec13b8bab198a2e2a5e2c227013e2fcc0058c2902962e7c0dac1b508a2304404f822717fe4cc460184b91896021a0dac2271822027c6148c0326a2306cb19805f00ba021c6258bc50c6606d2625c1bf037602fc11c933109262fd46a14c1b9822306c0414bf58c0a2fd260dcc112662027c0df81bb017e19e4614805f00ba016460d4c3f82ee06b260dd2f3036923ae302802d11d53046005802f01b9300e0dd81bf04ce02fa5fac02d187d23aea0f82eb29851f7631880570d524c820dacd79074a0e6c14e8bf482af00b430281f08297027c0a581570fba06d447583392c852fd606c8c11099a35623eec15708a2027c3ee81b482af052c0ab8c03044d055e0ab8d59029606fc0de8017183601945fa4c478c6e502a0abc227013e06d40a58157188e007c043809f036a052c0ab8c47087601bc0dd81bf04ce031c25c8c74988f007c01081bb037e0ce46858cb5096636620abc14b013e089c6148157044e306c6258c4718fb018c9964c7588fa27a2625c3a507360a7406c8bf482af089c60d809f036a181c32a8c4b0d061a14259826702ae027c25986330caa1a9413a8c75052e2fd263ac09f0966124c0258cdf1b563f84904945082af01bc0ab4c4b813e089c0a581bb037e030434080be987f107c91f81f09837340c04f814b17ff30a4113433988e6597a0a5c00b01ba00ec0a58cfb08c2002c06e8037029630d401c8caf007633ec0da8d1d299a33da0a5c00b036a0e941cd83390c72052c5ff8d3698132dc40ca93970fe92ffe0058bf3a65a03720a5c1b5067218e400580dd013e181c32a814b26310ce65f983390016037404f81b50c0e30240058cdb19d233cc5ff4bf38672002c06e803b036a027c103804911d6306c679963d17e61ee435493b7042218c46b24bf38016037401b801900f2065c5f94c1b801603743038c098caa18cc2f7814b981219541c985750d42052c6c24c098d0602ec3424339836a002c94483388997065c9424339867206d400580dd007200dc01d84cb0e5e36025b8c60529cd132e6a18c3f010e533469144c78c6e11b49954339801651ac0dac1b508ca06d4113809f08a24d446a341b5836a341c0788c90836b089c037809f037606fc0da83390032008400f8dab098e031c5fd826702ad0ce60da82270672132c5b88c1b09962f54b1f803b18112dc611381b50672132c04f8b7117f635e43588d0296e333ec5b88c0999f6039c6044bfb8c222342265c09f1b56002c9984339836a089c04f8339001601946148bfa86730ce40da84cb1837027c5c9c3a507362e4c5c144cb8672089c2658cd31a06012460180370cba30d2601cc29013d132e07384ca96e3032c265c6b109950ce60da8227067201ac9168c0301ca31f219cc33900d6039c5b8433997aa00e401b806b2c7e2fcc19c8bfb9a062fd60738c108673027c0dd84b3018a08e4625833917f52fce61a80e717e52dc691684cb0d62300a265c5870afa15d42c1922d1835131e6338cb4836b089c26381b5099600640108daf013d132e037809f037606fc26580c1185202fc5fa823904ce21245b8815697eb124c68744cb813e002c01b8c750996124c5fa92491a1f35d46d54c75807200dc005823917ea4a3c14480f118e9))))) (q (q (q (ReplayFast.packedGroup 6 0x1f948e7921cadc359b490f9330a43b2fcc90e87548143010405056df87ce0af420556dd801e004c03f56db8dd617bab6cc03929c95b5e2378534ad870b3437496c2aa2f0f3ca8b56d5807200dc18656d3879e59f420655d987ce1b6e1e783732bb11b5636d85dd0da95b461f38daaad9f0f74ab156cd8762093ab65c5f903e55b261d88250ad8f201412856c58016050ab61c3cf2d161d8ab60c311007a0c3a63ec2a118fa0a72b5fc0110016030ab5ec3cf0de616ac3b156bb805e4e82b5cc5a9098615fc28856b7879a5ad6097951d2b815ace02f8082ad630f84ac743f787b20fdab57c2410ea15ab6306860906255aae27396a9884a496ab53c60f0d0907ee09c81fb06255a96033829eabf757ec3b656a3877e0ae433788bd2d434db43a8569f861a5a34100569d8c261a123b7c6f90edd539e16686ed29cd500e3a59402ad37139c2d484250a115a66b4a806705355a5e2d491d4a83f1d24a0f569585420a6c31f8224ad2716bc68bc3cf0dd2345a950c5a925415a46006807eacfb59f4683568f8dd21e0c68355718b620f34ab8545189de162243dc3b107f91a3668e83cd037616c4a5d887b0d1a5144942413d8dde16b409e551dad1a547418655ab87da56aab46c30d0c2e0c423e7c7cf01ed08a618783ab03da08a4127413d827a4752b45c30f0c2653a2aabc03102851786aab825084170f741fe4209841608242f0568980c205b2b43c22b0499596e1f4965aad0b1edc1fe56839182472cb1d56818b0215cc285567f9b0a4082b3ec3052bd503d63f487cb019e03d2aa1c2b307c61a4caa1567b8cc656628dbd1b701ed59de2cc9676ac9322ec0179648aa6b1704a9a56798b6648ac1308762acef04440e3567580b2017414d567389b640523d2c1630f4954c6a98840aace318fc35141c581520712b37c5970e9d59b61e08bb2a9eb0f0446146e189da1c1c37094f4acd70b341a4566983023752b33c0cf1de959961e58139016e0742b31c07f117600c40e856619182472c648565f9ffa3b8c13f901aa69b016c0b64c238b5a4d325f7cc23176e037c5f7565da7163e6ab2dc78b0819596617b83aaacaf0b34387834aa3db0f048f65653805e09a2b27d56b2bca1deab26c2a1053618fcb25c05d0449592600880c0ac8b114432456438cc61aeab1cc2cd2b7a47c43a49638ac834c7436b563f876a1d4ab1ec7190f0158ee2df8fb0ac730b348f883eb0e964c4ab1bc4db226158ce3778137062558be15d91c2ac5b18ec38d562ba7ca1ceab11d537176558561cc8270ac0f15bc29a55398b8254e2afec6f70e6957ee9d488daabb7491c29c411f82ca110c29c411b823e000c08d55c58ade15fc26155c38d3e1a742f751eda39e1f941e5859f198a2fcc3aa839f013647b2adec3cb03f21bb418755bb80b2020aadac66f0456093aa41c0bd290547b633191ecab6707e43768312a5ab06cc96a81acab13139c9bd5577837a0b3c8e4556f8b3e0f04ab781c6a78707dc09983129063221c41893c2aae304e4b0a556fa43e22caaacd5fd2aaf20243f45553824e04e400b549b8152526aa9bd1fd07f94d2e1e6934aa787166c33993c2aa5f0f6c50d54018bc65002111c06704454c8633f9320aa1f03541525503873e0e4418754f585a21b2aa61d4c30d0952ce32694b2a9d30c3c188803d0401539e3709312a6cb1c349b254d1aaae20daa61c60f0c0e1cdaa59c6ed0e6d529e8e482d10bdd526e42c9598a90716c40ec546b826e4c52a28c127002d01ce200807303ad5116a5383aaa88700e4a6a543380ca11faa11c1d7080200dc9a45421a3fa0ffa853c2b5214d4b9e9739014a83f0b441d552f3a5e60c52a0ec3ab046217baa05c03b087150262d890570966075a9fec5b103ae12cc80a4879890621e423d53f989b6415a179c2f307554fbe8e793c9876a4cc295ac2af25694f0e0559598a77f08c414751ff87b247fa9d4c7b507f54e5e34e828ea14f0ed444390a7119a0e0c9b0c7b507f94d4e1188660a41b00e49064d1d879a34728e8c66d23a24cc29a6c3cb027a02f40ec53318cda56ea994c1370a1d4c86213861aa62b1094287487590ea167c90f9610a62717bc959821906954bce1cf8270a5bb09b4138822d05894ace38487130bdd4a161e68400a4eb0f8cad9526d8c4a4c4a909c74124d92eae22a8baa823b00a408e520988f24dba265c461099547860249638a3b7116cb2551a7804a590232ec45f0cb944ce30294d0a1b7117ca224fe188be50ca346c00d0d19334e3778cd29f630f8ca9c4db38bea59425bdc60316f536be1f695c49b570f24aed4da389ce57ea6ccc1dd2a6d36562e091da9b0b0f4caac49138036244a262c46509891e6e305879a8f4300ac9d44743809e4fba0dcc1b90f4103ee0dc80fa8d7f1d0c35f4cef877a33ba648c3e119212fee1e78bfa97e70f045f94d8180c64fe25d1c05f174535e601694509acb015c7f0423b8c0e08ea6acc5972b11351e1e495c29a8711849fe4d378056507a698c1a52b69348e02d90da9a3b16b4a9747858b4a1e1243dc1bb10f5343e1e381d481ff0bec07f4b9b8c2a2e6a026c0410099342e1e495bc9a0f16ccb034d0388ee502267dc06b242533de020936099e7163c2e54cef8b3a58aa674c5bb2aed337e0eb96250185336e09d81d899a70b3409e8d30998b0f042cf87e5239e) (q (ReplayFast.packedGroup 6 0xa3e33a828ea6831d0411593411f615fb61dc81c6acf31ed41ff565787a659e2973c3692cad07162ce81c49ceb39d497351db803e476ab9fc3d32e7d4e5e11a9396aa730f8ca9c4cd3879a334a5bdc02916f536661dc8d98afd70e940638663072609ba047c057011d4abe02b92aea85b0184a165515805a54523b4c3e10ed1432e02890caa9830534a604d5d8b223572bf4c53f14a55f9ebf38b470a9a2512bf3c54f0a96252257dc3e115f55f9638a8532afc75f8c2a7854d15595f8e48c854b12295f860b39436afbf0e341a657dd8e361cdabedca3119222922b19c3752c65537609194dcafb316ec2db8a64afaf185421c57d580ce4d52be9c8810b955f46034844caf9f004400580beaf9b19142f757cb94c65f2629f8a5e9d17290c738c53f148136e67458db91b8603b47384aef925a153c577540b8972502abe3c89b0a655e66bcc8eea846f08dc33052f3a5e610cabe2c57f0ae21432be1c3bd038d5f061e78762982330442e557bf9696152c5ac57bd872e0e3418757bb8b760f7496f57b9802a003c06157b789323a32bdac10102855ece2d98762af630f74909532387864c8a4e5c5910b26272a75fcf6d03863afaa15c4eb28555ebe05d92f3097d099e1339604af5b068448a57abaaa61002bd4c3b303915e9e4108736af035e044f3420b876a082a345c6130d15537627794dc99bf16cc915809119bd5e96304860d061d5e8e3058436af4316442c68b56ad0b271c0548b5096a727642a688f09297252c4a4854716a5252e2a6853f12952da61ee968492c7258c4af854716d1258e2a6853f12c5219e4338752939f164c2c7858d139d4bce02092f2af3f07844b446e3879e1b8c3b1578383ce23ca6decdbd2f064052bcec72b06295e6e054896aa8570b3ca1554dd859e5372bccd01501ce37d2bcbc5910b26163c4e8541d87965072bcac1e312d15e4e2c885930b1a275abc8c7e519dd5e3e3088430a8171844a054aeb89322baa6dcc0e701c636e2bc6cc2d01b95e2e775978b1d1952860d481a729415e2e06f8df4af13017cbc3c03301055e1605580a712ed0bf601995ba85e70bf417954778e8e0b34a3b52f3879600ec01f92f2af073a340768df4acd70184031966aaf030ad44ef577f8b22163c52b5777aede5ddabbec5910b1e2d3abbdc27b04ee4022bbcc7b707fd5dde53f9775855629babb9c6cd2d0b0ed4b42963eaee3279c15789e0aedf0ad415789f6aedb07ac4f3576b948e578c51f4b658b22163c2c68b64a66f172499b4c4b98963872b6dc0130016052236fc6df2db547f667791fd10f54f7e2d593deab27341cac9959eaed3183c3435767a4be06cabb2cfb12ec7485c998573d8d9a5cf2bb0c163042e0d3abafc6070c1e1ccabaec13103b15d6e1da91d09b4716b46d14c0980423022b92c5ad03ad5a46030816ead135c94b4452f5816e04b40e84dbda5ea36f40778e1c9dc70164b4880d49d173a2c6f680df1dc55d66006800b01a95d5e019807eae7f19f4372875ca96f1704067973e87e30fc41d5459987721664a5b57558c1e1bd2ba5c5b1025a5d2a4beca4503be25f241dc83b19215d4e15c96b0ad8f5b1c450575182ca01640d8548387a2520a66dc5ad07a202dc66d51b7815246dc5d9574fa65a5a52aeec3c52a791d46aee840c847f0edc11f82e705b61d42ba6c3c92a190bbe1d782eeae9702e40e9571385765c4aba4c26105855d1e41991cb2d9d5d161da8754ac4348acb128cdf26925882ba1c70709da14caba0c641260d1f0e11583b70f855cfe34d954eae7b042c177573b86b20bbab9cc00d002a051ab9bd5eb2c4a051ab9ad1cf266156d633783bf239e56d42b18754ab6b08ac1df873f100a1f0c16d95b4ae671c5439a5731a4424d9ab97d2ef0de92f161e98bc4960f0f4c583572d87a60eaab95d4630afe159ab74c0950acd230eb7488c28acf16a4261856709815ca615d83feae4f184c341501ba032406c3569016ae4b005400980d6ae471c349d6480f8e1e1e022b3c42509b90a0e1418813101e159c3e157218e324eb2b70c3c12dc15c7e01b8140ae3b1b2427782d6ae370b541a542ed85960bb2912c3eb244957ee1ee95faa67f11bc040476f87c21dbc37c8151267d41e639c90790e751bae285850d0dd610d2b8cc4dd20ad5c5e00a800f0181588e00a80c0a44f1b442cb8113244d1dbe2df876e82bb0eccb11415982ba00140ac57158dce1e8ab7fc8c31166042cb7f5713875e470ab88c3bb2661487eb72921f1ab103d615783b3015203d45d953a9adde4ea2b87c7150e7154362d5950cae1b14040a2570b805e0302b84c1510f515c1e169834c90ef1be443b47b38f660ffab82c45b0c62480ab80c5af2e015c0e34782a4ae0319ec372875aac7b0fb4b1e54b58b5e41bc3af86750cf652d29ffc6370bdd4f7e373875a85c300dc9ef93fe849b0b8412656ff8d9a4752b77c3c12ddd5bf61f096fb8cde0ae4ac747a987c21be499f8c90822b043408a87a88ea320bc4668750adf3085c14d549ba9362322b7bc22d241609ac01c96f58c1a080ab79c2d50dbe13a2142c03304050a06142838305015bc638a8167289a1fdc29c56ef8fca473c46182e911655bb637586df2b855bae30486f4add30bac45956e78dd61ceab72c3b90b32045c0e355738b3e045cab956e387b20fea90ec3c10b3e) (ReplayFast.packedGroup 6 0x1144bc458618c1a4ffac2fc74b0e8e1ab43508d10b0bb1acc6bb585b8336322abe6c74b0e925f32c2cc7470d41615e6c6871d1b2161563a58745278e61543588d7b0296364ac2ac74b0e8a34340a58d04b0a7067463c46678cce106aa06c5f708c65032c28c6b31ac5613e9179526b09b03c4649584b899a305403080fd254605cc048817917be006c34a9704b0932ed43918bb8a7ff1d2c3a493feb08f17cc8fa584580c24aba642c0411909610ec1b8baca85b36943568008979f117402487471126226435492fb272a084421f82750a2a1a9c69984cd180e0184a1680d302f2244c5e7538d8c3a1d1cb4e8d2f0d5a34cc9e388930d524e32c20d839307f1ab4699583d8932107ac1dc04923cd5a763a587452d3960e63a5874716fd60de3a587450d5a2ea4b4ec25d2d3951e62319478b06b11846a458339aae115c5dc5831b0622e6422d8d40b063114c2308b9ca4db013c936582f88b234824bed60d12f9606ec0d8cfcb05b0fd4643582b8d6235eac14c7110a65609e22c8c8ab04b356c22a8d44b047116422f8d40b0430fd4645581f9a42015c66b581d99c2015c6ad46ab8c761aaaa1ec74b0e9218642f74ce78e961d2467385ef0c3a18f4a1e981b8d623542c0cc6b11b25339e3098617303218943598ce6b0331acca138d96b02f188c3128cdcb02b1ac46b3580f9a5e2ef469258098bee17d46a957ffa356134c95456d987925ffaacac24703e1510e02e9786a63f1854bb3523f8286571c0a451a98cda35728c1c3c703a1457e27a86010dad0afe20382bea2b7077c5d951358d26484a891c3bf0cde35723f4d8090fd143261e785a52b2942d628e8158956300842fe84209123181455841f58052180c0fa45df86065b622abd4c90a3a177c2ab86d7115221aa40fc05b0062512a40ec31f06be207440f86a91121207e40f881d11521aa4c0a452d8a5a54ea859c45105c21fa284ec1a103323752849c4f915253f8e0bc80889e430c647904ba384b60132543c25b28851fa631a864e8dab18c498f441385c218d4b2342e18e4e1c8c3059809247e0b84896845322450b8691f87e908261b4cc0482e10c16183432685f10e4e1c7c31a8723213a0b141638a8704ea08e45d18453005a055c36a9182974745148af82e703de1fbc3f986a924de35941af90c90632592a3f4c6d33012182c3038723301e2e8a209c60b0c0e1834393871f0e461fa440f928f082644d4859915b1c1246a2209c6350da61c8c38f87270be2193430686070c1660243f4881f251e42d42f284131fc6424a85acba3213a3f8c229802d225a4d0c8c14fe3a246457c87a82e7048e07ba3f4d8090c16181c391923f0fd22e8e8ad845322f51fa691f86d33012182c30685f10e4e1c7c31a8723213a1fa4229802d225a460c9a186d58daa13d43fa866d1fc51fa68a2912322be43d4173824703de1fbc35487e9033e40f23f4c36306be0ac418c8d652c964322209c7e9210a104c35790b48fd300b40ab8f0303e6091c7538ba30fd1605636b85df258d48fe31a86d30c9a5172704c02d26851b4ec04860b0c0e183432685f10e4e1c7c391923f0da660547348e091c6a1b5601684f505ce1b549a158158e461c7c39385f10c9a183430598090c0e48fc72286d388b61184849915f2246068400f82e703e6090c3f787f306321aa445586d30bbe4514410924721924b1c7e5531da63a07ca91fd23f1cc611848ad523fa47e116c2309123034245148af90931042007c7e5824306320c7c92390c8a47f19bc3368e091cd2391427a8157005a48fac09c2e71c4560460c38ddeb01f1934a2f580d805a07d2c04c64d13d1601e16695bcb0071f94b62c8812369579e1ee85bf2bce082ab05c5a3297954c62bf85710a114e1e2e19554a60715dc2e85193a32613d48a4519baf9e2f72898c19f1bf13f8e4238422982316ec6084f438b521422558d30308451fa6043919b05ce44c2352ccfb0e2a491a205c4f5270d0b861f9860b0c0e183432685e50bce1c9c38f86350e46600cc0687e908160b84352498b80265b12170c5a325920b04c029809297a17541f3898b0af2574426197cf05c22f740d946a59fc619bc5388a871215102ec0685a3078a102c20683e5300d102e1e283e925ae102c15e86a4950f05e40448a87034211848914a879c8a38d4229818d1ca220846f5498bab3a54f438d47e98c8e1c8c38f87270c9a1834303860b300660344f887e90a9627a23f4c3f31fc619bc4f8980f078a54c42c882a7057a582c04d80bd13da16a42878509021615dc27387e90a8a16dc4c58ab10b960f0492281ca8fd3264454383c103961fa445186b90d1e1a4c7a18ac6b01f29c453a85450b5254cc53b523fa47e108ac06c9eb0cda0fcc7f1d1a9226a42cc8ad82e7005a073c229934322f61fcc410926f1fc606341b1580b87865ef42065809af7a571ac02c5a1300929e63388a788dab4c7436a58038e3e181c391980313e5601ea5e871ab00b14242bb85d4a13b42742299092b0070f243ae58018f1e341abffc7930ebd5ff62d381d8aecf16848ea5629801a002c03e9766a8a758a4341874b28a55c261659708aff70f243c9840eaff30adc43d57f786aa1cdabfac3b5056e19bcabc887aab9f1e44ae757c18dd25f02bf9c691236a1adc4518882afe30adc1fc574d8f225d32bf7c3ef0ef5))) (q (ReplayFast.packedGroup 6 0x2f4c5b74c4f989a03c43598d04989b03c425d874b0e8a311eb938d7697a7492444a8c58829f15cc2c0814f2a0e14245e94beb9b2e319c5f54bed89ea2ab25e9c14f01e212ec3338d772a0e35f43a284f517572afc3368ab696df009cc1e46678e961d14b93414f988203c613b87490e8a521c31180f10c2e541cb4086f50606053c2fb9393186e199c628871d18a5199e21d874b0e9215ec3a385810dee146c6238533158e30c498c86911899053e07886170e921d14a8396810dea0c0c1ca82771872347c0cc82d9290e188c2b98c870802053c6a693c7112e49bc93d83632f2a355c2ac871d0a3635520a7cc871a3e0e541ce8c672d3a2f4c5f68cfc81e3521c31180f1087609dc3a485730e8a1d1c2c085093012053c6a986491126225c97d926f28e6317c33384f9187260dc23f8b992a02423436082d90602355428a85431a3e59c41af85e32531199e6a985810ae6142413b839507462ab423f8033306e30e4a6398691a3d053e2c085730a12521c31180f1087609dc5d5814f0cce2ab423f803329822dbc453889327264beca3994c7184d2dbe31198488ccf13d427b8bb12982313a0a7d4871756188c13b866709ea13dc5d88c4f306e4bac636814f1125199ea4398090b0215cc284862301e210ec13b83950e8a0e8c5568abf08fe00cc5b798370622080c54986130cce61269c98c4e8ccf188c45386cf112a224c9c9888b2492199c6244b6f8e8e2b043a28abf0c4610ec39e857b0b0214d455d851b0a3a146428b8c6d16de509c44a92490836166c24287d111a64852a43c0f1087609dc2bd85730b023524c2485091b1613d4556847f290e61acc1b853518ca147455d586b9a4e362c1ca83a3188a61a618882e91525612607882770e921d1430b95072d021bd416c83033091619e30b950706065a0437a58658d622eb2c2bcc490d5a3132c24cd49188a349c27b9857183b066428d8c1d255960de02d81a32ead521e3008277298231143d0884524f660dc632851d290d60de01994c6b04b0634a645787863214545c556718d521d2c3a48747156a17bc321863b19b2354434d8d64aa032acc55686d1151d5306019830103524be6b6e8146a16b0d2c97c4e998d52224c62c4c4780ae479a609c74b0e8e0a34b384c0797525a745c84c01807a540249fcda12a0e3132078cb6101e224fc306945504ee0e9c1ce87471d322bfe14e827b956a1a4c54040f184f61834a2a8c9b01e2344449fcc0109b109ee13d893f2d3a2bfc5b0c60d0e961d2451b4aff9722183413b83a7073a515474c8bad171a0a7413c8a80927f09ec49f8ba884f700cc23c96f505fa0224041804300b605e42bd843b0c1a515413b83a7073a16043f48e99054a0dd426c84dd0a7a30042e4827b27ea346249fcb990bfa24fcc248bb11732183421d82770e961d242bd85730b021bdc284853309ea146c5b08a378c9617ba49fcb9904ee541c5be872d0e3e2e545da851b091109de51b8c07287a18d431c80a105b211448d58277306e15ec1ce83a30b022bfca8c8137069614cc605893f08b62ed249fc45b170a2e545c6851b033e0c8449f4c0b973a35b46458cdd1a4206748dd4c0784ee60dcc184c018b0a15ccb4e8a87098512ee2c28573097a319c25d4bf79ab6116c5d04aff8ae616046234a37946e09dcc1b8a7d974a116c6af47c78fb21f1a51bd83704ee119422ac459173909dec1b8033146e5bd405082773046357a13bca3701425e1c02c805d08aa114c13b4455b06e28dc05080332dea07f4bc3805904b629f422a8c1517be03846494a7db046352251bd78700b260dc2288a3715fe2fdc6028c010c1a515453e8c12980b2e8c9494c01b04a35ca5fbd837146e356a57fd8372f0e28dc02c805d1ab60e741d3829b18261d1c3538a7d899a35ea51bc451146e022213bc39d074e0a6c66c8c0b19fa09dc4f04a37873a5e1c02c805b00ba60dc3a583a70e920e8c51b8c0f19ba318453e8d5f0c1a2bfc2f7829b1a0218d413b83531ada0cac5074a7daf0e016cc1b8c6100ba33741ce83a314fa0d545e4c31f0692279251bc459146d29f6c1b84510ae61604c11982f23564b445e44a37af0e016402d805d008660dc53e8aff19c6319451b827517ee0dd46934bf78c6205e418f82150ffa4e0485a4a3798ca338c1ce857b0e961d1c1d1858117ee1a8c162863b06e20d4c6c6853d1a4e148c1908a3697ef30542668d8895ff5e1c02e805908a20e9c1ca839d0c1a515415284dd2ba60b1253ed787073a01642bd805b00ba60dc1d385810536619453e86350c6614f41ba827b1a221334602427b873a0e8c1a9827b18d613345fb427b84f6300460394c1184109eec338cd719e233ac291832304f62bfac33c4cd1a663694a60c523298129f61ce83a7053630546848ce304ee29f41b8977094fb3194671839d074629f46935865873a0e9cbc3805900ba0a6c3a587490bde18340fc8d09238e5ddabc3c4512f0d618e5ff91aab06f1144c319789306d2e8e2c285731a562e8c260586388ca6184c318d490af615cc3a5858507521864ba08d8d2f9a338c22891ab25260284c3398651b15619e16c95070606311469381972375619616c85810d9a518c1808d2700ee46eac1bd863173211445d0943d0c7a2eb4026861930c22e941d383951ac209ccc1b826eb0c7117cc308461174a) (q (ReplayFast.packedGroup 6 0x17ec181943d0c3a010413b847501125e2404191ab02f2348402d84f329923172351c0f1014217ec18186a31a42119c411c6ef23551a8e2fd950701e202841818c37172a00740cb827700961a8c69c908d10a61f0403c46a3809617ec07880a1060650f413b863b0c8634cc66b86b1271a33e2329c0f1014217ec37797fe8bf703c4050804d0bf6186460085730b021434bff92a929060dcc3a287470f2e0dd44768caa8bf703c4a1e861d01420b640268277074e0e542fd91ab255211d423984af095a09bc3298d27174a2f7c0d0801b1046338c8f092030f7a09d493793eb0589194e078804d0bf64aa425783a7072a12b413782a7235611cc23a943d0ca61a8c60348238c861cda351c7370c763132329c27701e250f42fd97ff235611cc95484ad0ca6187405082d90e8a1d1c0d0873b0f2e0fcc1b1882324de4e5444b8913284e4f1c5f546539a5e194c39b45fb81e250f430e80a105b209dc27985fb08ea11cc23386a3172a349c69a8d210bea012c5098d390c86335c453889325f62f3ca398c5c8d4703c42fd842508ce11cc23a839501420e8c188812b026e4d2c279943d0c3a09dc351863b0c86311c4888bb1173a2eb45c685f5304a13345c0984516f124463a287470342245c49088df123e1c4c38883c11222246cbb18c90988f03c4a1e86430c760e5405083a30622187413b8ba51abe3624671982518ca1c4c388984a8d4703c42fd84730d451a2e5da851b173917ee07880a1072a0e8c1888137287a09dc6a580890bf6311c34592bf011209dcbd680f1287a18ec0268d4b074e0e5430c8273308609ba626c6ad17591a2e1ca83a3062204dc0448c471a5e4afc329c63b307d17ee07880a1072a0e8c1888137009a352c1d3861904e609bc044943d0c3a0b6413b98610c6618d43458b951a4234bc6998d390ca642344268d350bf61af4446468b87460e7431a863906961d1c626868b153e245413d835b057a2a9a626c57b0b0214cc5c68bb5173a0c8428d8b3a988f0e541d18311026e349cbd68ba497cf1ab46ce4bd388d64e6a5b0c369257d2ade2e98796955b359c28d8da494eb340428d8d1894271af49f3932f0dad102e968840a8d474afc050468b8c6618d431c8da51a6633ac25dc1a12375102e600946285171ab46b340f181e212ec205828b0d162f4c6af468b8c1a61845ce847928aa1a2c6b3428b881603c41458d5f0d461cbc6b746a381e22d8435148418e961d242f746a384ee3b44333cd21073a0e8c31a86391ada42d466e428b8d46102cc308d490976199c13b828b1426362c6a485730e8a1d1c2c0850909ea2ab455f8d91080e1e5c33684d3156d0a2e01085fd30c209dc693828b19c601248f087d50f76362c92486172a0e2dbc3d0920d1cfd0a2ec308d2704ee1fdcbe6828b0c2e30546c580450fa91a8ec30840b3072362425d86670d5e3422205c0f117ce102c6a098391aa1102e5f384bb08161a8c33386b30be603c413b85730e8a1d1c2c08b9d1ace35bc680803318263374c0b88411a42284c20394c70a12322c3cb8c61298217240c39115187921069ec939318c2210461e46a38d4660e45d646a384ee11bc4f4440b97ce12ec078840b1ace008433385f301e209dc3a587470d6634046098cdd302e012453a8d2123ce35b431d86a304ea616c9014a7581e209dc5098bab1ad1102e0108be70976199c13b87450e8e29d450998391b421acc6d48d11080e326c3cb819d0b92102a53acbe70976199c2f982770e961d242b98581188e60e46998c4d0bde185c28482771a66068401087490e9617cc62685ef0c2e368420585c909ea1d143a38da917562afc312866f19d61e5c53a82bd0fed3136322864119d660ec6d24c4797ce12ec3338c470c3a1accc2f4c478cce09dc6239249112a4f1a623c6670d661d2c3a48d110c7a350c2f786171a292f9e25d86ad0ccd2f6e13a82dc94271d243a298668d1700cc3478277074e0e74a2195bb19ba303c152827f1425199e078868b1a82358cb4e8d0117b6357cc0a8c6717ae009c5ed8d5f0bee5a7468082770cce124c6ba9249112a038c607923b2a4e33725edd69d1a02319c5eb861317b603b45ce4bdb84ee0e9c1ce874708f24824a2a8aff1acd1a2ec30868b1b0e319cb4e8bdf1a1203b45e9c93f17491a2e3a5874716fe1a2cb4e8d4d1b26187c49f8ba90042353413b8bab1b2e541c9c98c48975750bc9da493f88de5e22345d81b04ee1a2c49f98190c265f34673493f8bee09dca338d108d1709dc44a92490d1634346338bcb004e35d424986668d17225492482770d62364c6338be7004e20f49da893e89771d2c3a284bb188e03c46ad98611ae62eac0788d5b30c235cc3458d450bee09dc3a587470c7a1acc3518d0504b60a345ed8ce1309e2dba345cd4509761d145e98bdb0d1635dc24c8bed957219bc539468b8e961d143454bd38072080430b8c671aee12ec6be8d450ae61d142c0850909ea2adc53a8673157d2eae3568d7a946f1d2c3199858829f1d2c1d3839d0e8e1a84353863f053503c60788d45175618340a7810b01e209dc51b96810e921d1437a871f0e5a0b646bf8d2509ee307251bc10b0e961d242b985810a2235f451b8bec975731340a7810b01e212ec2b987450b022f4c30b85111afa13ec5d54bd381e235cc62685fd01e209dc627920d17b6) (ReplayFast.packedGroup 6 0x1aac6b780692e8231cc170873b0c2a0c7c6c88fe11aad1aae5bb8db519ea34f43a587470c625b543ff8d65258e09d46398061184a09fc3558da8adab34f40788cd117922ee4b35d39523b52dde69e8bc919ea010c99287ff10a20c84b358b771add59ae8468bb896ef33d41d3839d00ca3094c1c8b771b514e263a5874908b2114c6c88d570c7242d630585ee97e318ec3a487470e36145421f8459216636425f3d3c1177a2f9c6d44bc9a16a33d469e839d07462fc402d8bc918e52fc669e80f119a20e542b983a317ba2fc404150b59a7a03c466883950ae60e8cb5d93a117e32fc40188c53061a07641728985038632aa797c05b289536761ce83a30dee42d25adc03127412bae0d480889587355c6ce80f119a20e9c2c283950ae62fc413884c304962baa55fc2bb25bd2af61f5822d059a47c4abb81bf2fd65b5400b966b2df12aee1cf83910619284e31a86d30c9d060e0c18f811bde05f479741838306373c0bd8dde929b2afc509491d923a253455e8547157525362a685431585247648c891d0a7e246a4a5c94b12992d560079388929b2d545ad854312995e264b581dd11e95dee1b394e2ac0b1ba4b0257638c8e5fdab93c3af06ba0feab6cc5c50ef15a761d98ac883970f040e5559581965652b3bc7911789553615983e32a9952c61f294b0ace30d9495c56558b763ec289ac3e32269577e805906104fe3bd2acad77b2cbd55f62dd85ca838f042c0e3556f86f6558aa64c3bd2ced53063c88bfaa9630d9412f47518ea210429a0c1b7077a0f8c9a054af9b560ddc3c895dea90f0f1ca5852758ce249d2a33c3e30d36033ca9a544381e232dc27a8ccca80b0e9ca024d2f9a5e1a0a88ac3c3222950f61f09212a85f080c13552538f0e494aa0dc3db07f9502681a97b7209d5016078826aa7d70dec99841c5822207129c6c0f1074e0e5415e826a988f0af4623532f8f2254f2994d03f0a3a3e1a98ec3c708114c3e1f48daaa60b0fa43c595d0a5cf1e0c5e252adaf2222028dcc59303c246e2288c5a90a214a66acf83d52811493e24292c4a47b1ba43c88d06a4071bbc99451e787aa076288ac365295d39fe1e18e7e89374cc433688c910b2126a81cc6e91e730f3c1884c1b859a0fb460d4f31876a55f23e6c3bb0f9a356273fc2cd06ca0c4273bc2cd06ca0f941a44e49a07a13dc79e4e3b87da4b9a6e0c7970e6936fe2dd958a9af735ec6e080e51cf135ee07580e11b8d359e07080e51b7d352e6e280eb1ced34de15e923c9a5f46f43424ceb8b8614ca673c66d2b21338637a873a98c7170c29a4c4f819e3c12626c3712645311e1f3930e983b169c2ea4c07848e055a602c45b08ca118489d4beb88a6116471d4891805a22425e7c4b324552e8e22f8e4896f312cc13080c296df1af45624b698786103a564c3dd07f50cd6366810b2add06460e1819102350cbe19a832e958f178cb2a4ac58c0600b498e915e957f044c087898e94272a4c4c28111121d264602e940492431aa497d941b0425247e27d8d3705d2493a48bc3bf0cde16443aa49118bfa2dba454c8a91f0a147c82448a98a3a146c7c8474f8dae3cc427a8f388daf13e427b90388d4717fcaca4653a09a116481f450388ee182ca2a44d5895a183c218850309fa1d5ca2985cd09a917ee016842084ef1694b6c426f808203c45ea8a4c81e31d243a5827701e21864050943d05b209bc2fd8d250ca613cc9548ba31a0a1a8c6b986d7263260aa36bc74b0b0a0ea42bd857319c21b5c29d9741174212ec6bf46d799c2356c98286b11afe18ec6bd46a384de03c42fd8d25287a09dcc3086350c72356c6bf930519c1194e13785fb1a4a03c4a1e861d01420b6413b857b073a0e8c2c086531ae6618431a86391ab635fc299834b303a60949568c1d18c606846208b8b1741194e13785fb1a4a03c4a1e82770ca6541c62081990d4635ec31e863f0c76356cc0e92ad1afd1a8e13785fb1a4a194ca838c41033203c4a1e861d01420b6430c82770e8a1d1c34786a330aa225c937927b06c6156c1f985c90f2e360a351c26f01e234ac3568d768ca709bc078943d0c3a09dc6be942704de09dc078943d01420b646be85f50ca635ec1ca85fb07460c443238d250c3a225444988a925f61b5c35e8d7f0c82190c6ad8ce1303a609470286b10daa318c18c8d050a2a2e2c2408c048bf709bc07880a105b250f430c82770ae616041818c011afa143462092a909f22e8c68285fb1ae617d4c1586538c7a18fc31d8d5b303a284c6bf45fb81e202841818619180215cc2c0850d2356192ca1e426f81e2247c2fd846704dd17ee07880a10bf612b437792a884df245c48886a30ca603c405085fb0606541c366943d0c3a013413b83a7072a15ec3a287470746160437792a9290612bc13782a730520b644908abf158e2b0c4c88ac52f2615340f0874e958f150c29f81b312392afe563853f15911d3e2dd85cb16d222041b191cf24de1d3c44b93c692432af455f898f2f26078466296c4923f17ec07888239046028248bc0f1014215cc2c08916922303c405085730b02244448bc47530c60222488c0f1122246ac9548473095e2e945ef80eb1925244607880a10dde17ea351c0f1014217ec1819507287a09dc61b8911172a1a8c0cb8d2730c218d431c84730cce34e4c0f91ab09e64ab2488c0f10142)))) (q (q (ReplayFast.packedGroup 6 0x11944f442198bc609ca0aac2190d41052e0a7819b0296055466a852317221a6634c81a71a9e536a34cc699154a27a234cc05d0119148e39288ad1a321194b28889325f642349d78d0082ab22b43a3862502aa2e4439587251a2a346435e8465156a192444a8893111a1aa43ee82dd0d3234420aac625115a055432488930a461f7697d874b307234043ee86d50c7629d2291c155040e0e9c1ce874715fe34420aac45908be340467e9839177a34443568d0c8297066c0a78991115a101c39285230c4a27a4232814b0af616040448179034e06a416282c70a6e09d411c8a8f0ff61ff4947938103e20004001802918a2309c1958154951f35941088053273631820a5c74b0e8a116422f8b9d173260e45d686ad175218440a545238336053c39289e90af6160422c845f08ca2a3c559852317392ace02e8089034e0234552c5fb30452a3e66e8cd928ae2e324c8c9e901e2116422f8465197632dca2b8b88915b1cac399c0f10bf217d466646d9aa4e19243108cf08da711945d0414f829e34140cd857b0ae61d143a386d28a4751bc29146d3880e2ada360c72b0a191a962b98581276517ee2bd85812536148e29b8cfa849303c45c482471751053e19e814f1ae6148cc2e424581e209141248cc6848b091c1228be28a470a9c25e874b0e8a184434244bd81e20e9c1ca826926a250120a7c33d1ae6148c153819b3056351407880870e961d140a78ba108c612f411c86892d4e124c6be8d79249222546d987251afd12f623180f1010e00b43a5874517ea0a2424987f50d06211c3078d431af9053e0a780f1074e16141ca85730e8a12f20a7c5fb029e00bc1d185810122528404045fb80b2053a25ec4bd0db1148e19e8d770d6635ca19ec72f033509261248bc6843b03c41d3839504d616042bd85331a222eb4556821d08b62bb210ec0f11996091c6c9419b867a364410e8d6f033615ec2c085230e4e17ec29986c108b6114c5dc86a51aad1b066398db5073a0e8c9c48cf506a60cac5524523867a364410e8d6f0336148c2fdc7270a3636d2291c33d1b2208746b7819b155e148c6d486290bf6214c43686c119ea015c108869b8e8e1a6c55a46c18af6160440085348bf71b5421f8cf500aa20046394523955e0cf46c8821d1ade066c0788cd10e961d242bd87450b0218cc559872d0bde36c42f8860b1aae23ac6298523109a1b5467a880113221b4c29e4523805a492494785fb0da207ca19ec21d1ade15ec3a3858108b20cf46d485231b6a14cc28d869116c5148e19e8da9043a35bc0cd84590c4603c466885f90e4219246d8889511264a3c97d8b7b28e613346298c73184a069407e833f00c24abc0b98cf50a2a4a6c3608bb8867b08746b784590c46066c3a487470a4633d431f8733067a4a6c390871b177236c428a86c1278a229a399c21d1ade11642bd85811b6a14cca3f452388b203c466885f900ae148c6da9651278a4f9a291c05701e2334422c86230bf2549c702889306324bec5f8445d8d7a180c8af88ad0f5619bcc06421d843a36d42bd839d0746160422e8d570a4631cc29b851f19f633d41a9832b1676117c2308d91064a2ee2291c45d043a36d429194ef1b21148e0788cd11aae1814016819b0e921d14310845f17564e4c9758db118a6225418280fd034a49241ef85fb006e13ccbaa8ac288bb08740cd845d0c8a18dc6c885230e6611943528bb88e67087422e86450c6e148c67a8a8f0e662ee2291cdb51b2233d4639851f06564e0c5bb873088bb08746da80f119a215ec2c0845d1b2217e4291965111261aa45e48c730a6e4e9467d8cf49793087422e852303361ccc5dc8a8f1df633d2547c0f119a236d46c885f92ca2007c44c9395009201e40ce8caa8e67066c352c03529b5148e22e8d9108ca2ee46c1805f17cd11763a58749216908764f4821d1b221904946874b0e92017c2f78bb90c1611846ab421d8c820874a2e8bb8843b2084639818b01e2334400f8465008e01e49ca88990bf2549c9d78cf4833703c46688d3d17922ee45478d910bf208740cd8d6f104231cc2328047036a1a9467a419b81e2066c668421d81e233445478d910bf2148c10e8d3d17922ee46da86210e664ebc6b7845d0d8a4da40bc8189032a224c6398c5325f603f4a1286c08e672a3c6da87331b2234f40788cd117922ee467a94131b3a1fec231928f1aae4bb45bbd39d18a52a3e5478735151e36d45e48bb91a7a06840788cd1003e1d2c3a486090bde4ffc31c8d6f2c6233d2547c74b0e9218d4355c2e10bdd148e54785230d5635bc67d839d074634ec4108738951f148c3558d6f2f9a34f40788cd117922ee400f86090c1636c46ab93430fea211c6a146ab8a461d2c3a48a8f1b2218e435585ee951f03c46688bc9177234f40cdc6c5033632aa291c3191a7a03c46688bc917720e741d18cf506960d244108a8e843b34f40788cd117922ee41ce83a30a460c6410e8cf5069201a4547cd6f212a59ac3ff421d8a462f245dc874b0e9201ac10e8d6f0bde1aac6c8845d13d11aae69e80f119a22f241ca83a30c12182cbd28db130660b9c54745239a7a2f245dc857b0b021aac03580671ade31cc0c48b771b6a14f4191852315492dde0358d6f177203c4668874b0e92190c2f786d30d8a3642355c0431a7a1d2c2c283a90af615cc67a8b771b6a) (q (ReplayFast.packedGroup 6 0x160425e860b006a144c21b850d103e199c3038503806a140c07883a7072a0e74a8995bb04e22f92303c57b0b0214cc2b987450e8e174c3cb80891a1e181a333c57b0ae61ca42c0860b006a10dc286881f0e46144c2998d03074603c41ca830f0e961d1434283390ba646f4303ca95152e5e7c45444bd8746053c0cd82490e46052c394845d01e20e5418785730b02142454983a3073a0d2c0788395061e12f427a8d3519da58d46d644bd87460e741a58d1f19b258d46aa445d81e20e8c1ca830f074e16142bd839d0ae61d142c086392d76592c6cf864f04e20d34305881f0a12130c3ee927704f635345f1845d09ea365a22ecad7135602b4590427b84f619bc3368ad484f72c8c3388ada8493053c0cd814b01e20e542b98745074616041248b951712284c3948bb5061e2ec417382190c72367c3278ba90c1614245cc84f508ba2ca210ccbb5172a0e741d18219171909260a7819b029603c412489e908c2116c65b8513197509263948a13003e0924305851328aa193c31c827b097a116c69044bd88b635a41738c0a84f70e8c1ce8639069616042bd85330e8e2ad43338aaf153e1be45568d3919e21a6c0d097048493160439485730a1203c41d18395061e284c124827b1aa612ce23089e884f7007c1ce874507460b9c9a1950115261fd4c1888470342350c2a0890f1aaa2a544528d9b248e336210ec14f09660872123cd2505ce35f2122cd1f05ce354a10ec19b029622b439480f1074e0e542b98581043a182c303850904d6091468a8991172233f427a8461163509162c085730a1203c43a282450492091c6668cb708c25402124c5810ae614243a28d35132a5402123c249048e35346cb8461039d09265388a6d05ce11846a9424581e22e545c48249179a2ec210ec7490e965154391874527fe17bc31c827b097a1b6425e83a7073a18e414e85810af614cc3a3821d17ee544c1228a7b14d629dc3498aac843b18e41d3839d053a2a043338695043909ee1d3839d28aa0a7439480f10e8e60c413d8d33199636840e78d50932b347c2308b94915b03c41ca83a3115912ce0a7814b033603c41ca83a3096622b6394830e8967066c0a5814f0966016c39485730b0222b43058035086e512c28648ad8e46016c39489950b0215cc28488ad146e29f453a8d3507ea327253ed82d1a3d29d627a8b1b08a64a1cc108d20946f03c46588d151a322dbc67e48ad8b0215cc284839d072a1024589839d072a1024587857b0b024a1c2998541162912ce3a2819b0e52052c4ca839d072a10242bd85730e8e160439185370f2e174c53e8509115a12cc5878b150a822c4a259c32514ea12ca456c5810af614dc1d1839d069a33e462d88ad1a3112ce07883a7072a12cc15b8a3704d62b6253ac5810e5215cc28480f1074e0e5453a84b3146e09ac15b8ad30a822b5a51bc74b0e8a181c34144b381e21d2c1d383950e8a28dc5478607096609a43424a8f81e20e9c2c28395073a15cc13584c3056231f415a8aca94fb0c94a8984bd177a091456c8ad1057629d24cac7290fba00c43918f2f0e520e742bd83a30b020d3429b83250d2e16042bd853707460e741a68991072a10240788a7d132a31dc62a8cad21360fd499c8b3694fb16042bd853707460e741a68c5d19ae34e4195851f05762cda4cac5810af614dc1738c9d18da33b46d683f5063e147c59b499181e233e465882e71a2922b6191851f16151f7607887dd196633341748c2e8fbb4c3417382eb186d1b663038684848b03c41228cb11796092c68646978c72592a19ec32319e108661a59634829f053c4f48ba514fa60d46b982191925053e044814b1ae603c41ca83a3029e60e402f8d890d2e0cf4186813301051a5e02f80f11986349c17295d718890cf664983950ae61d1c2c0869703463114200833d1a92142c27b86998d222caa34bcd27073a0e8c63281ad00624e841a48ce30bf70c7c510414f9abe324c0788cc31a4e0e542b983a30b02053c0d1830d188a1004172833d1a92142c22984f716350cf662280f119860e9c1ca8035177a1a946c384af17be09c40e1824b1329053e6af80f11986349c1ca857b073a0e8c2c08c650a6a06b44f4851d0062114c9d08d490692338c9ce831f061e362c1738b0a8297066c078857b0ae6160419e814f0296330c34c8ba50bf6357c04490a30352319429a872b06ea311428e8d8b0a1a0bac27c8b268bf7052c19e819b029e1a645d286d9182a17ec68480e9192517ee36c9839080e428c2fd86968db315ec2c083170c824e6c85185368d331d143a3984d1a12101c3cb87250b92324c6c6819d090e357c4f484610432352234bc3a7073a0a94162421981ca03ac60a8bdf04320c5a243c04b08b64fd222ac45b13d1052e291814b029e11544f4983930ca1ac43598d9308be2ef46a844558296053c243845530462ef422c9850890f052c243819b302e15ec2c0872b0e4a1ccc29986d911261aa497d869719e235b497f8d65212a51cc610827506323b1463746978b0215ec29986970b0215ec29980f10db22254449928f0d5251fc65d8cdd29da4bfc9d28bd7181e3184017805929b11a5ea3f8b9c890f053c0cd80f10e4a1a649d7852317122ed45ce85f90c42115439593691762225444986bd0a364bec457888d0e021bec21f83e100a21a5c24395348a47) (ReplayFast.packedGroup 6 0x2fde1f783aa84f35654b2f8ef104f23b825fac6e90f452fc62dd954c97cf0aac06791b897cb0ee45d94bdf8b8a1dfa5ebc36f2de12f36203900c979757242e84bc98f120a8a5e3cd6b07fd2efe2c891b495b316446b5438195b20e049134bb98b2258fa13fc27f20fd2e862e185d096f716cc8f34b77a0fa0b9c8724b63877e46a259dc35705961ea259bc193033a067c6e74b2986da05b2593c193033a061c6e448cd9192233440487b52d920e0c1fc4b238946162258ec0d52f152c561bb83c70ea12c2e28d904a91871f948e796ef11863fba57fcd671a952bb62d0959c95b716842738bf923a92b666ac87b72e4d2b5e2d085d09597134c2e84ac39f3a525255bc16728992ad63c7955095671b9c8ea4aa588d614ca54fc5c72e452a5e26985d689630b94976819909612a5606f8dfe952706346eb4a8f871a0d22274c7190b8e13a4ae18f7e933b02ac054899c95032fac71b4a7d8022002c0604a77826e5d9a147c2cd06ce0c4211ac235051d29d607e840094e30aa49804a6d8f12200a51bc5c30f1e17524d5c3b52af20ff24cac375035926462e2878d07d21df24adc7e5239e5bfa456c50d177e1422452c5b32b3e341c329976890431f948e794f523f21d4a401c5a72b2d099600f804918d2084a12bc25704ca0eaa3f0d3430d7a1fbc45787008f7f1714353476980fa332239ec5f7009254a4a3c46d980c63982369c091006e42c2352c5e906d20b342f585e326251a6e15a94212c21194e1e98b072e7e492c303c6770bdd17ee3878c748a5f170c06d4309a4d250d2131c03904c60c2410245038076502c21c86150ec5135632b8093092112f631280490bf2007c25e821309aa01e41ac92972a4d13562fc91a4897b18942fc9346894f112c2f48490894b171c386877888bb1174949848d094246ac05084a502564a8c81f92930942129c032978a894b46ac949857f01421bbca31445da526123425084a50afe46ac05080410c3212f422e8085002e50aca6e9179207d117602e805b08ba017c8008f852086194c9ec9040897b4a4c5cb84a1207d117602f840b20490f7e02f87e086c300f48d6433d92b6547a145c03508650926310861f1b49087ea55834d043d086663682e718b9066e00f804700f105660788c768297052c4f4414f81fa068c01883de8297052c0a78159029e052c2328459275e2e746ad8bbd1ac60a2c60986b31a0105669d798228297053c0a5819b01e20e9c1d48395074605644f486d304920cf410c846517122ec422f8b990c2a4e7426a8273061a2df45d48b7504e20b941258a6c867b11945ca424988ca2e3210cc0f107460e54366830f073a11945c482e708b208645ce8821069217ec5c042478b76495a122c0372a2908761ab96e2836b4ba429a4159829e052c0cd87450e8e087412285f902b2207c38e81b519e2335c618862125da06649c987f3251e4a9c66c927b112a0fcc01a86150c921e5c21b84590b9213cc66e82470aa906d60ac881f0c4a06d412489e9305e6104c0741b587460e740ac881f01e20e54186871d069609140da833d06c227a422c8c41187a2ef4c1c985686c318943a485730e8a160461c850b08be3f8491986f5167a183c3368c48867b0c8438e8c50836b18942fc92ed03320b949c987f3251e49bc44a835f2a4e0c8422c871d1ada35fc6aa8bbd307250b20acc24502b2335c62b818d036a30c49ce8cc119b106d697682e50fe649bc1af871d06790566122815918ba06d461b871d28b634e2124cc372726347a0dad39d1982347a0acc159036a309c9ce8cc118bd06d6976819905ca1fcc937835f0e3a0c8463741598bf215ec2c0818d063e014ca308fe1036a1fec3fe8459251e4e04976871d0a6e05649ce939b187905666aa851f02b109160788cad0c4a32cc2c2857b0ae61d143a38581048a315440f8c2f03324e4c65b80350c2a10dc279871d199e0c8412487fd212a084c65c804f17fa1efc66586ad198e2ef40434249a4de49ec1b083f30f2e172429785551972091e28a9178848b1894078831f00a63f8465b939d185e4e1438e851f199d08760a7814b01e216142bd85730b021ccc10e8cb3195a09143ee881f18aa0c7c0298fe1036a32dc22c8087197260e45de8ccb0d5a331a122c0f1196632b41228c55031a0c7c9ed424581e233341d18395061e191c2c2857b0ae6160440f850d185e13e458d84590e6e208465c421d8296053c323821d103e1f7412287371042091c67684f9186109162b985810746207c28687dd01e20e54187864716365e9c1224247829e18940a5821d0e6603c41d18395061e1cf43a28747048a549c58f8b1d112a224c94786a903e607bc01283bf0cde00041088e052b4208ac34987691005091607883a3072a0c3c1d385730b02608c22c80351ab635a497b8bbd0346358c28686a5187a12bc27c8bd704e24d7a10ec14b029e087402f8647251a1cda10ec14b029e27a42bd85810a6a0e741d1834901e20e54187982f304e087422c819f1ad23374630881d063e1504585421d88b2199a0a7c14b033615ec2c0814f043a0924394872308ba12f43ee881f0a6e0c94303866713d2114c1228503048d1a1664182e71939199e6b482e71a41181e0788cbb13d2114c0438cb70a072ef428144bd8296053c10e819b04921ca4391845d01e20e8c1ca830f0ae6))) (q (ReplayFast.packedGroup 6 0x5e423293992a4d1b66047901f07be37f4024801f010a4e7483285f50c8e1194a938e05112a0c64398928f080e52040f9449588ca062c48a43df95d6021206bc61918010216042901f092a416479d8ca101ae37f423283df20921b64817875718763fec02092cf149a419480585f5279530ee24a9059010a407c1ef90490eae035c6fe84651e7617e461d93cb201530ee24a905901ae37f41ef90490db240bc79d819708ca51bc0d587b112291d5e312861f2016418403592188db30f7c824849520b2035c6fe8465010a407c79d86d91ff612f4a5c84b12016187c18c9061051a1f7a36cc49520b2035c6fe83df2092119479d8ca1149a402c31284c5272a22649e380091ac241521efcf3b01ae37f40cb849520b2119400e8085203e188c1ef902f297247d47fd85f31a5600221efc49520b23cec06b8dfd032e00741ef8ffb00824b3ca42906487bf065c36240d781ae3fec2ab9049092a416431183df0bf23ceca5c902f0db221449ee46d9892a4164311803528e6531c7c84557806a11acb59440ba75e402a1efc49520b211648249055177a31a467a800881af125482c80d708b2412449f905481af035c824893f08d60f7a06bc0d720a90f7e042901f17c200d430c8203241a46ac94985a909821bbcbe240d7892a41643118619010a407c9068e91006a3cec23a95bb01063bd402d90cb1f21021606b8d09092a035c36c8ffb0c3201048d59293010a102c95f8202810b1b647fd91ab09e60f7c824849520b2116467c8ef501ae016430c804109fa41942fa873729b6080c0428f9105b205e42ab43df87be035e67c8ef5092a1d5c824905920aa035c68847579bfa41543ab8f3b003a125461d90588eaf125482c86d91ff61ac483086190bea17cc8328009095a1954341875720cd344623383168db333e477a84951a2237f4047900b20b203b43588e9120c2024436c4d11a0b2331c5de905499f333e40738dfd1a1311d482a4cf9892a41640718cf91d2134169d7904899f34d44663c6b300110f7e24a905907be035e31e80d6972f2f4477a49219dea2e5c824860b08ee248224ac4951dea182c82a847328aa144c83084cd20912f4682a860b08e62486a2a84cd20c1227677a8a8701be3a4222eca8724ba10ec31b846929e61e6c8d5845d2581125679d849500c2016403280631f2237f4824900b003a2dca24ad29d209212547fd889d1bfa3284663900b1e76065c00e804916e6455c22d8f910a2a01e43dc86a91aca3c8484a489d808211dcadd44959e76125480587f9203e4154a8984731d2203b46fe80352b75125624a84971bfa00a482a95131d22065c22d804900f2469c3dc800927da003419c449780b2531206bc6b120c1023e047904901ae37f402f905518d2418494486b120b1035e06b849720b1035e04790490d66035c358800904ea2e0c83047b188ce41523a1c0e71de9125624a9048892f023c82480e71dea12569ea905481af0b743548d10811f035c047845b1bf9023e06b808f08a640ea047d055011e18c402b849681af023c318805701ae37f482a84952076125e5de951300123a4478187ef0d520acc1084495811e035c6fe905508f210ec67e8d05214640ba06bd05501ae07c60768e9081af007c04795132076181406b87ef107e039c35181f11af23bd40048239092633e206bc63100ae1aa4108874304ea036477a408fa0b2227406b8dfd01da023a06bd059113a1ac464f8ca320aa035ca7687ef0fea1acc35492fb108e002497f86d5177a16f481d8bd11726125c24a954f09c61ec244ec45920b1035e82c8459011f3a442fc863100ae327c6518d091bfa007c68886a9113a0b7477a82750122035c0308f911242023c03c4d11803e17e43f782b903e134262fc94390d5253ac97f8ef49a0b053ca668f3a829f18c402b814f0ff6213410997870da933f629c88a9155d33e69a486892c4a031267ac6ad20c131663118c592726224c79d92fb117e51cc7c84cf1832e062c79d86d31f2133b617096e699c7166c242856a99bb1cd4859873a99b30f54bd94cd7808e062c9cc96508533008423082988fab11843ea4173801e002c0b94cd1877e0adcbbc8754999f27cc4f5859b0cda493c3aa4ccda4424c62664c5c70e1a1e0c1f7877c98bf171c6644c4186d2310212bc0f104ad29360788a4c8ccf199c62f46858d0a05621b0c0f106c12fae22d8bea99970d64b844cc982ce5c82663c0f12a21330e07894f8997703c48d64ba18b422e8265bc049276d2ade1b78ab6956716ac5594cb3878a5b7a658c3e52ce132b62d0953298370da460d4c778c0a603263ac3b322b507d617581f48bf703c4a6b44d58f1217ea254c4a909a90a16306828498df0e54a024c6d8cf24efa634c46f279d317e0788cba98bb03c465b4c2f81e230ba62ac0f118a92e260788b8898b703c46674c5781e232c211fc24b047d314e15695b4988b0fac9894c4187d6539a61cd78f25e530c61e697aa984f0da4b1c428781e20a1a179c0f105e530961b7970e897348ac37392db09721422365c2d50d9530863739588982b0f543d18681017a520ca8392dc98271e0ca864c0f8262520a605c6e707aa04c496d93150a1e4d445bd48658b2227ca151c3e90f160a8a409c4eb0a1513461ed855d0ac21344409886506fa4d825fed633009a480a5fcc7452e59) (q (ReplayFast.packedGroup 6 0x37f4042903b08a2114ca2f904881a307c4031900b010a40ec01080e701a21ffc9ca91e081a3018c8058085207600840688189109103460689049023a3e44034928920a904760689049023a3fec031900b0092021481d831f258e0834315827520c2524400489111d22415454393d50e86407a068c0632016021481d802101a2214c0c4c7c123c10346031900b212a0c6c6b2827505fe04747fd86d501a20024a48869520c103460248085207600842fe8ab1083e03443dd91e081a316f47c880852076327c65184190f423cec0c4803d0f3a022c06890b11de90476031900b0092021481d8021193e328c30280e7023a1eec3dc9249251e1aa497d8d791726055c0f993430b2a0b6c171905503724f548248d65212a1b54115831d09c616f4242882c837341943048239010a40ec6bc849317264bec35480632016181464f8ca31dea05f4a088009122209043348e912d7e4a2482486311aca1b54445827d09c620bc35f418989ca06e4606417da0164184aef93b8823b018c80580852076039c01091e081f31fd442387a71af1039e04284612075018e042903b03123cec15f8dfd00c63fec073901f0ff23bd402280f9205e118460440f980c63fec0be82bf1bfa062479d8801048a1cb47c8884520ca03e43ec811c81cf018c7fd9055057e37f4042903b03123cec0738ef527aa412422b804b181223ac110902e80c70afc6fe8ca107be407c07680e71d223bd401c806319750f7e15f8dfd0ff2227219cc06b197505f615f8dfd03123cec0ca817d205e20047c842bf83123cec31c8ca10bf6592c7fd82bf1d224154042903b08f24cac0048499049611e4042903b0112591c1b78609205e419417284fb11210afe02e9055044711e45ee4189831241520f8c19b205d06260c4808520760ce46fe81f108da4124454804b100240bc3ea82be83e30ce46fe80852076062428a8cfb2092115c31c932b00123284454880100ce088c817836103e206847fd8ef5234e125219cc1890a2a11e4192881f11510916042903b0e5a350c83242218e5a41920c4c18903371cbc833418986723bd4122819b1bfa40bc31c81f10fee088c11090491f220624042903b08ae2abc5eb891483e307c46824339848a066c6fe8639010a40ec65080630ff248ec1b0901f20c23fec82a93d5265641240048457009618a460392fd087d09168178ca108a20914824806b06c23fec042903b039e0afe83282878e52419a122c19b1bfa40bc31c843b048a088c7c88189036214e44814245833637f40258451010a40ec650828700c61fe491d8361203e41847fd8629087e03b44268e9124924a3c12242879dea066c6fe81f1899a418414680e7203d066e5ad80d788f24152042c0d720b202146fe84971241035e0428dfd1a120f7a042c0d720b207c47c88085209201a494e4085810a035c82c819b1ff654648178ca1007e07c47c88cc3201603f40d0845b050e3bd403086d31d22006c48991570f7214543549095063205da143c0d717a241620f8c08501ae41640cd8ffb2a3240bc0d0806f029a06c40f885391152246a0f8c08501ae41640cd8ffb2a3201bc0a681b1205e0684305803f08d24a74a7e94f3273a10dc009900b20ca13cc40e82d919ee46f40a0419b81ae41640cd85132091066e06b905908b6012c00f81f12016066c7c8818b00f21eec3dc928f25f651cc3149061172e1fe414b901f29221a8c004419b83e2402c04280d720b22004817814320ca066c9ce41f1810a035c82c845b003e00fc5b986311f224154a8983391d2200242ff8f030496469c3f7826502f21aa418c80df1aca3bd413a9688833711cc82a41438c06007c8ed82e72a35035e04283df08a2035c80586d92092188c0a18b9b20ca066c7fd86c5114e06840c58893205e3e4497d80670676307c955419b810a050c1ef80d720161b64824862308a218640cd8c012552019c81784f3304a3e420a1d05507be114404284af095a3a4400481431ff6469c0bc818b050e3e420a1c4ab095e0f7c213842501ae402c0378085007e066c600801300ce06c48f4814281af0f7c25e842703e2021406b8c011ff5035e06b87b90d520b7413a87bb251e07c4047801f0512407c11c82bf20cd12f606b939511320f7c2288085173641942fa952681af01241ef8451010a035c7fd85f9003e01e40bc905508ce41240c58f9101fa0a1c5cd9065114e224c95786a900c2599c16e428781fa00fc21284af095647a406440d783e2035c04241f187be114481781f1097a407c7fd87b1050e3a4412d8cf720aa12bc9548d1d01891ec631283df08a202143dc93950d522264a3094271f22419407e8b9b13aa46f46424287803611448f041f183e20f7c2288287205e402c25e8ffb18ce331a143c6b120c248ec3a1419b8336407c36c80850c32300481781f12092188c03783df08a2191c1438f91090212bcc1284f325510a1e04286d30e85066e36c90490c460f7c2288085007e32843d8902f050e3fec5268f91031651cc988819a949b34c404247b1810a06843628ffb0c3248349418e910012006cc2346d98f620f7a24ac6d31d210f7e1ef83550c8e02149ce873687bf021481783df01ae3fea1efd02f0db2402c1ef8dfd149a021424a8d311f2129360bc86c506de491c82446d987be37f400f8085273a41942fa80490db2) (ReplayFast.packedGroup 6 0x119466b480d86564e0a3ffc5a50f2617523fcc5c327591fde92f8017085e142a3f7c6f30f451f660a585888fab1e3c5e247cf888e11242f1800b08691f1621a8cac8f831ed4b4e47bb886610c400594de8f6300d402f808082bb0aec0ae47a78d2257ea3d0c5a707a232f436984008f330b341b38dae8eaf0abc98047438d2254d236cc2bb0b361b5e33689aa8dab147caf346bf8b462b2a351c5a324c919a63c685d48cbb0cac13244d1819e0f6c0f585b909a24b7c8da837d101a21fa32bc2cd1e711926250935d256d18a689a856128cd17ee22b85eda48a2f922edc59b2af913961e08d5c898f0f542d99620897f0ed48ff963e897b015c22993e727a62e4a24cc4ad2f1d12561d897f088bb16ec53044578b1e55f220fc3d519bd10761d897ba8833147c28d8fb688171e8c3cb43df802e05040a380b12e490e2e8de84de86c300f4b7a434587a2075a1a0c22d05490cf61cb920e8673146c822431d9072216c2dd85910b950c6e3c496d885ff192c4f442fdac863362171c86f116d0b764679562859f3edc28d8fc0857f0afc16788e9022e254a167c10f0226272215fc9a71262044458d428785d60a1a14bc6bd293d0a1eb2081f284af183c32b85ee8403095c100427d80a64fea122c72d210109061d797ba8443169c9be42079e5a0bac80e41ff87aa304a0fec6e72d3507c6056955919dd06e61df88870ce654fa0cdc5bb224506561da81898b2205f6337930a829f134c9a2411d87de2f7a08dc6931e45046677b8a951d25045692f926681f32d9c5d989dc81af491cbe340d38f220f24a5a40858b5e1d8a031d56b2bca1de200ec78f28c9001e1a28341075500166468819000a001c6fa80d3067240d400e90032a32541c02490270faa414a01cc4692739007679a8819000a001c6fa8a8724ba5bd425f9409003a4b3c36b850f032e0dd44ac401d903237d464680070672400c0248f35204e065400e4007807a3cd400280d3206a20646fa8a871d1a006c01c8461010a065c27b90530a1e4ed4801883f1086211442480490f8a1f643e091e1204e018c00380f9014e045406b893503ee24a207cca871d1a183408d82d91a2607fca048239015d035e54380a9022a0dd468984bf1641034e020845c803b40d401c829920a5001640c808f103237d400295191e6a007494e90350072143c3a7846120a64ed442487c11bea3cd40cb891928f606ac024946f2005001640c8df5191a409c0d0808f253a40d401c84610042414c14c80050092247c80183611e69023e03297988073323440c808f200601ac65d8085007236f2047d035103237d423095071e6a0124047901528f60cf43dc85db0bfa1aa4108904f196e09d4a489050811f20646fa90352a0e3cd427b802108c2023c42487c123c21cb4813408f8042541c558841d209e124c689825d0d120c0c17c9038810b2a1c3fc978a80c71e6404e8118809f018c82c80852076117c04780d3010a018c23f804e81a7035c80f806320b21d5c042903b00c641642fb934700c641640478dfd01f23bd4032811d01a63a4448981a1031640bc7c8946f201654ac16e40d381ae407c0478dfd00c641646c080d317b6402a08ec0852076018c640905881f3018c82c80852076023c6fe8021175641942fb80f9281a13cc8d2808f1bfa018c82c80852076011432e8f3b01be51e474881790342062c01b902f10963e4207cc06320b2021481d85f72461039ebdc973681af018c82c86b120c2331c0318085011e013c23f80d7201637f45c182970e85035e042903b00c641642fb9527011e37f4042903b00c64164024889311321aa49ca92ff28f203b477a8cf11d21023e0319059010a40ec027905508de3164824404f811e41540319059010a40ec0278dfd0042225492487a71ae9023e042903b00c641642fb93690c92412403190590c4a102a027c06320b2013c8248623010a40ec67e881f27263cea027c40b009e3fec042903b00c64164047800917c2407c06b8ef50bee4bfc35488932a4d035e02782fd1ff5023e0278ffb0066018c82c808520761acc80f9055127e0224add904901063bd4047924912223a4412d96bf2f9e52ec0fe408f8ff6033c6b2404f80c64164027889501ad013e0479049010a40ec016806320b249249478d750512124c11c80e711261aa407c8009158e41541038c69062e3bd4027817c81f3018c82c8085207600b49478289249219c46ba40e780c6416406bc085207617dca9340d18bda1a1a047c08f203e021481d802d00c641640378c9f1946415406886d501ae1fec6b28275058203e426340d78b7a00b42fb9249251e35d45c98289090a1654271939f0f9e15aa068c02d109a214c947886d051251f46b2406381a237f408e8f3b00c606a40c4808880c7047479d80d71ff6039c0688dfd00c6402c042903b205e066c23890492152053c7c8419b80c6402c817811d1e76039c0688dfd103e542c7c8411d81ae3fec07380852076066ca66902e81af03446fe881901ae3ceca8c811d117e14e206bc28701a237f440c904901ce021481d84f700c6402c31894cb1f22035c817805b02160e2c14283cb20ca0c4430082cf059a477c24440d781a237f401980d729b5062606880d71bf904768178063201603446fe8819209218c407380852076541c83284f5304a348c7c840e781a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xebc10e4d3d82ca34f242ec0b110b9359e02f81aa97f30b4c5fc4d4587a215bc2778345080202dc0a34d1580be4cfa5a6cb4f169a35645884c25984a46f41788d45057634544848a590b1e15345308d1d145e0d745e34d159a8a0aec61291bd05e2345468e962f075e356e6898a269a2b0bc418e91bd0b92354cbdd83af1ab6358468a89e29ac3153452f4d5ba37a241c68a88f89a8b46f41e882f12c1e292451f858f2afa220442b8d450b5a34741a28a2301362f74523967b25b535166128d3591fa34ce2a68a40984b330c8de82f10b9234cc69a8a4914b228bc15d83af184a57ac9158d452cfe04840588d5a984b292415d8a690f2e1b648e883d90c8e309451d4d35a37a0f440ea8d5305e2275469a4d5ba02a352c26f4d538b1a163c5294d359a66330c1e881d5237a0bc45208a231aa634d26abc2bb202935563688a529aa7164452082471ab10bc6178979e9943139c2d48bfe85e35e0c6508cbb03d60f440ea8a41198646f41788d35948e57ac9158503024202c400b8d51023e34ec3b484431a6935462a58a3c9a97005c08f87251a753516661922b016257ac090801702ca3614b2b872b0e3a06c4463c05f0a710bc60f58d33144646f451f83d103aa29046508d590776230442f82f114924d9434791eb0b7203a4aa742f187a207540f58a411a66288c1dd91bd147e19b42c682f1054e474a178c5bb1986328411686d11ab20eec2a588c1118e27a48e588171a8a28c438a816707d60dbc64a834d023e0b241784d4599860f441f082cb0ed61bdc08f82f1080207442b7856d016214dc69ec161002d0bc61e8810b02420bc400b81ed016209a2698c161024206b2650cd3103ce328469988f7237a079c47f82a3247a242465189069a6759946994ca183ce34c48de82a3194223dc484886311fd32866988ca11a731e44aa54ca19a62343c15191bd1a72295c50a8a59144e32845294d39a37a34c41518d389a77005c3b495f69a73172406c86a709b634e478d8a1c9a731a9c78d8a0d143e0eec348885501de47aa69ac72708fd34c699b8cc31a6234ce09794dd2b8202c400b8165132934c60f593371a6229246618d33148e57ac91581210162005c0b286558e1a195429c4d3383d6288c99b91bd147e0f440ea8a4114223564460885f1a0934c68de81eb147e218c5084d2b816202642b8834499b302c461840d181fe3dd466c85e701a1349e009800b028d349601892f88e1716cc3854b6b92ca15345b549c98c962722690d5e90bad347e15d8a65251628124aac3d32a192016b9f8bae8f872ebcbf7424d900a0ebc1ed822b049a1f0a42ec0b7002d0bf6323872905f9099e2d9812f0dd20dd4be0826716f51c2e40583ef07aa06ec3a2968f0f061c2c683959f0dba1b9456395c3288a1f6c07f82d72f722dea385c3d50f06341cb8094b50dba1c2a405c7832e7e194c583870bab861c2cbf747058e0a570a24ec4eb12a909461d8858f015619c468f8cf30aca127442e87b51016094268fc3b11102222440287b504a309441c197f884a302ac33882508d8f1b1ca464d1986d2538a68ac6e92cae59ca689c58f13a9181e33e86069a23163c89a4d09978a4fe2682c5b9019e1a54aa747c1977e220444496ef0f81176e0f0966d248a176a0e4c3b9039133f69228c7499f7600c63a4cf98b46173426987d899eb016c0bb4cf1806a06ca66ec7350e76104c50947e98e6a33743f4873a99bf29f49964cd78cc65712668c2cb2ae5331e1e0859f0cda526c9984cc387a24bd265dc3771fe932de9b688bc994719b45f84ca1acaa313690b8d588ad30af46264259a43a5f4a0e6c5690399094e12982590755327e09781ac990b4d3cacc46d78b360f6c15786d690c31d24961482b90e620aa1bec0cf0d2a0df23a1d54f0e8621841bd973499031a4c1bec66d056647ac35b837d06f6476262cc5a309a6559a61dc18b1f252156336859b2b32215442c91cb11924facab147ad88f6190443c46bba9e24af493541958d2a033c3d640a583ce0ad42c897f510a6065448b866f07060d74464880911465b24b6686bb014a17e40f9861f0a9e48d260fc2bb0639134615d869509a1303644088892dde59e2604d245177d301e0ed887490c752dc431953897c322045df4189877e06225efc09b0acd2f761dd91a897b716e48914bd1856a10725d9c78b2a092e5e1f4878b2b5d2e4e2dd95be970752c4bea8cb096e70fa49294b5b86ea56ca590c3dd056247047d84b1b87ba5fd2575c7952a092b2e5e292cd0f452ac61d893a2955f21fc8e5956f23512a5615883db25bd29361e084e52f761abcbd849d58d225ec24e4c44508fd26ae06c8ef692ab04a4b5449538f26541218ec31d041524fe9568cf2926b0af41b9932292631e54a9e49218852587a48fc5b92351246e30a8430922b1bbcb4d49138dde39fa16ac2d512a92446388873492071c4438385ee91d719f43b148e982c602e224ad74709292296377946a8cab1e0c252959f0c7a0f543c184a5296a195445248b782ca227691580b9816602e400b489186ae1f32429c66f19a1212e44088831112473c45187b52c7e1ae41ff86cd2ec5212601d933c897f0d5c25f48438d1e0abc268482f90b62efa401d2612149140e1ea85b30a062dec01f8b9b0872184466c465786d2195a3c6c78d100520b63ca8c1c903b) (q (ReplayFast.packedGroup 6 0x1b5e2e480050f320afc1e582f118261b5c06c84db1dd6033c50e8cc714291b5e4b6897f0dae25da3bac2bf0dde0bc42e4969b2e3112d6bcb82bb096a16ecbdd85cb076a1dd225ac9d3096a27723ccc7990b920bc44af859307660afc4d08b1d17ee26d45fa8797194e309c8fd8c1b87ba0f6451d4bf78b2633ea58ec6e1045a0bc42c983cb26ca570c0fc8b1d0cfe09c404d8b47b0065ea258ec5930766172426d8c8d184e16e48da88810fca31d451983d9157d26d64cf8a588f330bc44af83b3057e0aec4da87a307fa285c1ee83d9143e283c3cc8b038a9a23da4e2d13514b126d64af82f11343164c6b5499f85765eea4afc2bf000a0bc44af899f0dc22fd4bc991b5111225fc3da89d505760ed41ff898107fa0d549b283d92b86601c4b8499f89a225b24afc005139e0afc3efc2f112ee172426d8c8d20ae2754268898112da1e0c61384b512fd1dd643f91cb13ba59544d046e38b5e1b8a25ac3b505761b648f583d907b61a3c4dc9365133d0afe15f800505e21dd43ef84b512e6164c8da88810fca2f94bf6810b2d5628fa25ac775000a0bc44b98593236a22043f284b48fbf1dd451147a3855e506a3c0c58f13691dd615f800505e21e044b48593236a220444487e50f6a31d48d996e51b32087408587a32d5623fc3ba8a328f4724043ba8a34866b5a6c19a96aa8f030afc00282f112de164c8da88810fca473c63a91b3144e1e045168bc50f06275451747818b26042cb558a2909f258fa3bac36f192912d65208a232dca25ca15fc2bf096a135e27385ab07a61b9c55992db0f464aea25ac2bf0b920bc408a438b8b22164c4e2411589ce052c26e9057191a1e5c2e3870d153e14cca778069209a4f0422593652c7a41443c085e30bd203641cc86ad0d62413c80a868304c216a49b584b5022a4f4215fc2bf000a0bc42e484dd20ae1e0c1c5960f09ae164c2c689be89af172c52088810a961f94581438b87162754244c5930b1a25e21c5ca610a96294215fc2bf0b92001417884dd20ae1e5c38685c70eca0e2c1098f7f0d3e212c3ba856f0afe13b427781650cf2130499680bb08e1084e2e484dd05e20364109816102ca11c405d87de8717172426e814507163cd215fc5c9000a0bc426e90570f2e1c342e3814b09ae0fbc7bf868f057e212c27695c309121dd629c93c12db6359a244c5f10a2a059c0b285292e3a40fc2448cdf27c203546de800d2b75122611684892f3239d4b5d829a891332349eb978b0346020c0d38f350eea409c81a84530911212e29b853302ca4f0215fc5c909ba5e4c0a297e71e6a0afc8da854f0a96257c15d884a8427172426e82131b5e14e226bc5c909ba135a587d6db035d2c0e5a389bb2dca2c3a49ed135160503d64c08a5901ea287a475c03525c521368c786ad232d135ebb884d68fbf0b1473a4775a9e200d4bc54763837a5142205c70d0e3a102a38cc035007e06aa37fc3d30dca23aa109cf870a2a013c29c87df2006014c317832b0dfe22e4436821289af0b1480a44cb87a6192c39486070ec511c66bb80b5002d0e2e15f854b0a9e24021a2c747045a2fda17dc6f50e6d07463369744839f11f4240864d0871001661283d1000a16b466d8a9f039e04c469e80b103b1073e54f870d0b8e139c29980690b5a04f466d83d1020604a41ef410387a21002040cd5114810016612870d07a21724002808102ca040a040cc250e1a001429c808100ca017c00581cf275e36b417885c904720e2c8de804f068a5e64219825b1f0e400c6fa9035010e18bc302865c839f309438683d10b92047c040810382c221740e8816110ba171c09681a31a7a4c9c8de8d2b01b23dfc26d82931b79020638685c71b5a14dc2778da8800b309438685c707a20bc42e491bd000a135c08181cf03a2100479a80b729e215bc81a8533099601a40408df4839f46f42e3881f257a40d40e78069278258f493341cf9bea013c11c8533207e15bc6a2908d068a0b6442686d3251e5e6463b8dce82071c3402791bd0b8e36b429b85391f0e0d142778d45275e53c442e8c1b200640d402f832b1bea062c230893c800b46f4612870d0b8e1d1c1e881bb05e233646fe82fb03a2100405b856f0a6601a442e932d02060014424940b08d653cc398979927ae1dd4827904d0d5a4142002c70d0b8e14cc2289057206a11c43978729000a409c82981cf010d11c6b6e848285f7171c3868cd9237a03f417d92b7007e1c6421c92670c9a110c02d848085f7171c3868cd901fa1d1c1e881bb1c0a01a40b6885d07da1c6417d814708e2003458e471986d21c62702c8bf08f937f68de92a499b314dc66c8d4485f7120c0189327028e0bd41d582fb0e6d13ee8c6918b1eda451c27d86010d7a0a1a6e7c25b010d1c661f6871907a206ecb32947704be08bc6dac16b02d2005a6d9c2d70bd608926d8d7e11b5f4ebc55b4cd98a7236b42218cd9068936a642e83449b4736a46d14dad8ade53826d4d56d2b1119e633f86790bdd35de6bb80169b430f74b934d9f891a49826ced6f5014211fa6cdc731060a1ce26cbc0f12cb12bee1f18afa92872c344a183571271364695b803108fd360e325864d0bdd36067e1818b1c6935fe2768536961b0d6c1ae8b0c9afb1c1c3034d79894e16226bbd32726d535d60188b7a9ae7051c00b80b116f535be0b3977a843b) (ReplayFast.packedGroup 6 0x1493a88f48bc3079c36b40ad99de02b42f04acda48a532236bcacd0dae11c41518a58959b1b5c50a8471226a2abe6a9974d2efd1b5e36b858f08e235dc55780ab0aca0ae433882a32fe62c222b2c58f0ac92abe6bb80050dae11c456682a3159e16ec55784569aef1b5c2388d11054635dcaf18a689aef0a8c0028a0a9aeb20c45054d5181565e6a6a2ca69110e282a53cc9090a9e294232fc65f092124663368a78921f0e5cb4548df91be246408b890e8daf35142388d512e9a35d42c791350dad35d6ba68d511acf1534530465f8cbe0eaa6a8cd5110fe16e46794d578d22287a6a8d1cb11ee54e44844d45854611c269ac3b1076a2bca0aec1df02b917ee0f085fa99c71cfc67142018c26080256dc5c315b50e061ae838082eb2cdc0ba4bd787a22f5a08fc3b9023d34ae1838d96900b1e0c4024c9f86e2327a45bc161116d34260f096e099f707a46d04ce186ea581266fc00513dd0b5638482d4972f0f0c5cb47b188d61ec266cc05911751a961f586a491870f04461495b8782256a55fc1eb157d08fe39f823e919b0ec446643098b420c2234dc1df0d3525360bc894c957b0f2c55e4bab88be2eaa57ec3db07b22bf2650c3db07ba287a589c35b162532362a68a52846308bc118849088e3001423846738f0612922b2cb63110e19cc2b292c490f70f6c154887a96270eccb71411182222c4a538c3b114e10626156818898ef19b457c4c6daf2e172a580c3d907b62c02623c6e10dda17ba11bc48f046d11c699b85c909b60b0c6ab84708e7b00bc6ba40e781ce48aa231c4630e7930e63928536985b1a44a1e4c25818e3094bf5465d8c5e1972612c66318592fde2b693cc97d315bc2b6853497af4cec42e4b1d845e0262365c0350062142a33fc05b00be555231fc62914d113b627687170d950bc69c58a7d0cfd0016002863f2a0a0bc257dc0cf143d19feb11816c85e318fc17885c91a1219fa55dc75d1afa1cd24e7c1b3173611fa33fc67f000926d638882e10c9d268601a97d68eeb42743ba8e3492bf53bc299463f800a0a8c1e2895f045a24d415e83e70c7e5d644d08c7d265a48840328061040614e45f4826a93430af411683c52abe34da0bac1751b9606646f7495f800a1e4433fc2a305e219fa49ec5e32931247e39b85e70bd6193a486c22d2cea020c01996528c7f127c623863f1fea0db43928efb2bb522aea7d853890cb5714299467f90ca19fa442c0cf12191ac681381a11be91abe88486af230e1ac48c846af8d5e1acc8c447ab837a4a023bac1971ec11dae9728ce08df710ac23f46d78a9a285a33fc9f509bb44d44f044d78e4611fa265c9030e7112ee2b78dad2a8a14ca15fc05b2cc5097e97796ea838b139c6a2412b842e05aca26411f8596043cb9d411588ca117c71c40f589ce524a002c00502560712002c005022a07145e2979304be580415f80f505e21724b0791b510fe472c69a83752062221452484cb009e047c39c864b20ae32ac65391f105b211e41128dff09764032265c6f70eea1d9c3478c6c84bf0bc407a8115042703640fac7591ded07161788799022b071410982bf0b9204ac08a84d6838b07d4109822d01ea0afc1e5800505e217243cb8bf50dd2097c26d84cb038a0dd49e1905312be004452084f5206a4aa421c86112f7a178c9108271044a337c15241c5800a273c07a82f12c1e172c44087e50389132e07a808083eb084c1f787470eca08b415f82f10472145437093650e1a570c0fc86ed09961934a59804f2642172426d8087191a414c82682f50d7a188479a86fb03ea1eac45c44cb857e084c9b286e12b861bb40fc870d0e8e0fbcabb8765045a0f2c17882390a2a172426e8087099619fcbd792dd04d602d414680170086013c646905320061af431786fb116222e4947886d03ea4c9479a82f5204d132e38682d904721b5c0279053206a1af463b87f31156457a238c0d90ed5102e59a8b33082e2cc20e2ca4112e623f40e28a3e8427172415f84cb081604ac4da821329ba047c06c84708427172415f84cb025626d45fa87970eca102c109476b9dd61d660678a1089bf0f0448f44cb857e1b8407a800505e217244d0879709ae1ba44e78abb06ea2f5c9e184df12be08bc524960f15f6484c2e5868f10fe472c3b586f70e6e132c6c185710eb2198226fc5c909be1b5c82990352f7e13d449e4abb8b920afc4d084d7136b03d469a49a181ea00141788783133f25cc52396e1147d257ea6e83751a750c4630397c084bf0b3438a83eb06d235bc12f83112d820322442c5c92e3111c61ba83cb08e207dc05d813315760b14134487da71603223efc3b52351135e26b87968f3317249fc477586ea102c48186ed05c21cea36bc4310c2a30e225ac4e70a6601a49d640f58b9200143cc82bf05e204ac26b80f52f2e04543cb8ca7184e12d41d989b51836057225ad7970fbd04562e482bf0256135c37086ef09ce0bc42e38a9f0e1a4d9429984db2b8601a408a8c8d03f210ac613963324ce143a095c2bf0dde139c1e585c919425a6ca318bf510fa1dd40a5812b08161e5c2e38a9f0a6601a4993801724ce06fc0038e3a81eb1e6415f800505e2172436b84d701ea5e5c25a83b3133d135e37088852d7a135c2d58ab30c0e132c09f871108824afc26d8539298e120225ac6ef0b921e5c25a83692e65))) (q (ReplayFast.packedGroup 6 0x25fa82cc1e120b1419619089e4a0b341944b54aaf8312282a4e2c2a320b22abc4e25059a97600141519058a11b260443a8a0aa0b34164846509d8da606c284dd061141104f65f3813d13c1301e0858e92922b04ec4848a790a9a2454530413d82763a4415185c9000a04f42ec9057196e490c04d82ac827b426c84e8005027a301c2dd91232119301e4848981180e282a09ec005027a40bc6ca9048a13b44d4534509ba07204f48215095920e07744bf508d8c52282a833cbdb120d2b365ed91b5159a297a832c18912fd4186b0d897ea0b316e4b0c8629130132de0f388f4855b08ac1568cb7122d415e0f38906a0ab245c4f9505183ce2422827ca030a9627fa824c8f5208b153450150438b22164c4bf4be793de27842688be69a8b351452c503b92d6245c4bf50398b22163452f502f94c215344844be797ce27825b0d7a50e6d2a7e2e3870d153e24542738e93096a14cc933928716c12f9e00289fd17ce4cdcb0695ed29765daa5f3d02f17ce25ca817c13d1482163489a8a492d1e40865ed8a4699a725e4530845d1de90ac6158977498270bfc39b42d18dde0dd49a582d1027a334c1e696332406010460996bd18162b1ca6a97dca03f07844b641c7877a071c749501d8a7e285a73bc1dd12d9087e10f8e768d931b2416b500d87aa4b6a66bcbf31782026c66b500b855a402a4b0c5470a7e2582805c5bb0d2619c444f4ffb8b1a27527f7c59330053f061d882a92d0d3cee1d981e31e7508be117936a9f3b3fac0d84f3b8b263cea7c8c2c32eee40827bfc5910b2626ba79dc5b915293ce65df89dc9e6f1be460847b7922e1edc43d4f2f87b23c962c983b3157d1c2638496f296430ec45904e938dde5a5a413c58d236908167ab82e505d241f4102911285db5d7c91442df85960edc41a82df102a0bb23fbc5a90fed0b7e39f8833106a209c8e796ae85b7057cb83424f845619bc39f824f05b608fc749424f8e7e56c416f96a1049d1186007800b02ed045608a84609e4337e40cb8f369b973c940c58dca9c8f394c22c8e469e3700fc21a4f0380d205ba77dd3b128021bd277ac3b3164105ce0b99370846308c42c44ef183620c140d54a8f871e2a3a169c2d3024a5592770c3730db70f2436d4ec586de50a2749c2ad2a41243e27388ac8db71ba4a60890f0db53a462d78da08de71bccb4d4abb86d25b0a24ac35709291f0e0d88feb0e6d1dee3c1970118261b9c9ef838f071a49fc33a8baf0bde1dec3198730846b0fbc3c197010dc652d41c787c32b8608d42f747c38f061b7493f46e38bd21a7c3e1467b8cf61b8a538c22b10f62eecb664911876229c241dc3dd10751df61e9877c901f1a4c158911890171fb42cc475b8f061d6a1f6c3ed101d201616696b68efb244455d413387de1e0c3be4123824604cc00b477d901615b4af8877d0d3a20123add5ab0e1e1f6c1b785770ada1a7c34e82d50bde1b94baf875a9d1b170c4164e7f8b4a1e4ca5e41f783ee005a73ac5bf2ec91f4e2de87d294e356845dd8a709903166c3368c8101c2550a410c5a10a190f061e0882084171ed41054073872208cc0394e6186ae2392230d14708c2394a6b9c79f1ae52fe611683eb17f12a066028a809293239c4a48117125d18363068314868b06ec1e883449c731e24b004e378e1a0c6a4e8c85d197926664e8866f13310a1e30182869c6b05445194e058b225d126e7d7b92d7e05ba69ac6910d6d34ae1e1953c9a3305445184c8d856e27da59fc4db0f06415a56fc13b14852af61198d7685df1af417743fb88ae21fc44091cb10be0fea32bc7ab028d158637486568abb151c66f45218a8e27ba274d4b119622d5403393552d3d133e1e4932e88e3151c1c043fb8b1e07a21c0c13b13dd07ee2a38a4283d31d042428691242a558c2678521070a1f4209dc0e7027623fa0b4cc2707522af209dc0e708e232340f4800502d2171c66493650e1a34d4347813b07020d6c1ec96e31072216c8da856116ca07ec273958487032b7c0528b3e83f734d41fd88331072217c42d91b50aba133a09dc47102d232346e780e7027505a60028c8d01ce07a40fd8a58827733240f481690276295c5298381144d04ee38693650b8e139c2d68a9f2dda143429984b50a1204ec9e094f308561cdc19884e883f72ac450041698e2a0fac0dd83cd06d21a9416686e11a3204aca0185ef02d23104b4681fb002e0c3c1198d2a9bfb0f645194dcf81ce25dc07380052c3628026d7d8031b3136a62c989d4991b32340738a3e991b32340738ace991b039c64688fe9b431e44a8b4c8d991a0a8c0738a58991b001407385bb1402448c52b974d191902b633882b701592b7607186b68bc3569c56e40e78bc2039c47e8005266e23d46cbc2b504a102b61d891fd070602b2073c2a308e20f9c2f089090b76001447a961911ba365c07389069b2f1784002883111e917862f08d9705464cda6cbc5e1000a11c42e48cc909b61a246bec919209d17860f385e081cf5d3436d80e68bc300146be8a0b01560ae42b2825114d217845244d7d8b1e16ec2e5888110ae35f400289de9afb02acad14d7787d64c6a677c66d12fd2af61b48abc96130ed41d9897e8daf0ec44b545e1ae9a359a238c471054617820c4c695031117862f086d7159f079c47f45e18bc21b5c0f388f68bc3178448485bb0bc2) (q (ReplayFast.packedGroup 6 0x91ebbf94bb208507b66d08247079e04bc5bd8ce105a2026c0f6856514810f3e4b98b211301091e4b582d1140506e604080e713c219ec34f82470a7e0f3c04080e70a8a091c34f89e10cf608ac2db813d026e1bbcb1981ed056206e41ed83b125bd06e65238a3d03724c5451f43cf94be29041ed97f4848f091c09e8375079d091e04080e70dc2091c09e46e18102039c29f813d2bda1a7c33d83750b6e278415886e12c665af465a81ed0cc60b245388a49268225ca370ccd314811a7e04080e7027a3b845cb824797fa14fc5308a5f048e1df233dc08101ce04f45fe853f14050f3e37483cf0f065a4c68b8bfb0e7615b49f2877f072e5ef4b6094d48acb21ec5dd8fc0810304f45fe80808ac3448c4bf43bd92d6343c4fe431d87b228e2040c561027a0204af69039051e04bc18e83bd13de16dc2e588811112473c3da97f907b21d7451c43bd827a0204097828f2bda158418e83f320720dd434e83bd20ce20d441c91cf10b6172c2dd8d44863b04f450489fb07b20aec18e92e114161a745024561827a0204af69039051e0dd409783cd0ac247bc982918329760f9c8e3856f0ada026c153854b2a3a06cc4ca806f2722035c19e868f0cf61a7c2e585bb14d2159452c469f91061f2c07b467b93f650f45054561a04227f2147c12f079a06ec16683eb17ce0a3a1ded4dd025e0f34ab885b12d3e076416383bc8a970dd4097918329765afcbdc880502ee327a1dec397073e02cc05c8d3d2cea06ba0cdcc7715e90206040819b13ae282a0cdc0810912066c09e856112290206244819b010219ec4b983b1056e1a7cbdd8980810312240cd813d077a1a7c2b080811836152c49f97d9027a158460d83bd0dc124fe09e8375157602b45588a588a97152c22e86e1856e4b7a040c13d06ea066c3708e9101023a2a370c19b0d3e19ecb07893f147d19ee0cd96d102790206748867b010115861ba83cf0e8a137c2b0467b8dc21ba41e7867b010a19d44818abd9b061cda55dc6e10dd20f3c33d80850cea17bc4818c1293af066c34fc3ef027a1e0c1ba86e91a2e08d45fd856d2c561dfa34ec3750dc21c349b2869f0d3a570c62396ad0e6d25d689189d683375e4c09e819b1576280c29f8a05054625d45058915985a27ea0cdc13d06ea586c4bf8915033642324bac7151add24564bc853f0a9627bc48a8974957704f41ba8a0312d6413c4fe853f13de24545058a9f8b76298e1ee8f24922b1b84386891526c929362dd83dd157d2456a5995c28d4b3544bc28a0089bf0b343d283e302450fb603096a487c706fc55e4311844a0a7a16ac2c72d2907c639b83e3087105a65a88c91166504f609e81f10b9224d426f8c2702d21a942c185750afa329c1f6879705aa0c421f6ce3b051a0fb20e8c8ff03a2241a26fc7eb03e204f449a8cdf09be16dc47e88fb1e5e23723f5c54719be04f2379c96116d50e064c096111415071e2388906827b04f40e383810b6e11c447f890716c623d20e3c13d180a071c68e86f317b64122379c1c7027a34746b041c7827a30140e385b9157604f453141c7959a071c48a8a9f17b641120e3cacd027a410c37981c712e62c6c4b541c78b762b3409e90430de6071c4658917149a27f20e3c7eb10b653d460381c6959b04f4821897f14122c4c48a8a9f15992c4e09e86f3148e410c4ea46f3827a2e5c602813d0de65f645318abba246151c5024a638a8e298a379c13d208624542dd86f312d628242a68a030b52139c1e097d28de716ec09e86f31d26042c82185cb224622044bf87e52f851bce8218acd03f72f6c4bf413d83e2576409e81fb2d1e11c447f88fd11ea24242c78bd083f707c4aec813d08e223fc47e88dd015a23d209ed6931d2204f447e88f51562242209ece912d2604f468e8d3303f6282c7fd8a0283f72ac46b3413d9d225a4c09e81fb0a8e347a09ec5b90b5e2aec7489693027a071c37985cb0a9e164c4ba41c7891246d209ec8890f6a04f44fd89fd162625aa09ec8890f6a22043f2906712e604f42c981c6a0cf306cbfc5059a48e592c321853889d30b341e184e88cf7178c2f2867aa0ab1e7cb48500ba0aa277a602d06711e92fae078830e974719b4acc4a81950230145f58ba297f71e0c5fd4ef59fb214748b54d11887211f25f3d40318812716119936a8f6f039c0f881e709be270a1f1c5e70bc61c6a0f8c9e101ce07c43db8b9707c6137c477913512110f8eba683e291df16442c988ee8f6f151c073477d922e280a3aec91713f507c607389e103e2151c47e84df0b6e237482183b3152907c64f080e703e2137c47e8f3b11b9137e68e83e283e307c45fa847083e3039c4f081f10a8e23f447a87b7120d07c607389e103e2137c2db854711ba242477a88fc89bf039c68e854707c714fc48041f1879e2784b4796930dd21e0c238875d0cc623fc47e88f503e2237209eca41299225ca073c9ef17ce278409e84df000a039c15181e107c5039e002849301ce163caf695c101360a8c6be8a691232550a26fcbe7027a27844e2877d054634444c084df14d11df6249877d01cd0f8e4b5898107c6402a4e2c13d0926039caf68cdf138935f6af18ca31415271624986890b92136c6be413d97ce278409e905913891df61b887910dd21df47705059800a0a8c82c8a011b2a296282cd4bb1d22001482c50a383c2) (ReplayFast.packedGroup 6 0x490c0598d3a83db0ae40f643b1876202b4151870e8763020405683890ac219641d8921f097e29a232cc58d2146078415c81ed1301034e3c883c901a65c0483786750c96132a2b0c96f2c3216ec2db8a2f054628aa25fc5bb2c3110be056879116290ec62b085bb211a27721cfc1e112dd0e26a5780ac84a342740d94241885e25ea095c377036103462db8a42815b279c2dc8251025628040f5808113f20ebc2c780ad0b9622243da87a313ee090450580d107110906bc08240871346a4504425184a20bf60f58d9685630d5c4f2425185fa04ac056808104a25dfc5138a57073e0e24ac482b10d9a317c25f8a3287131bf441788ca85fb02b4128812b073e0bf41588c211aa50bf6664867310862852158cbd114b109464f781eb1b2e0bf40568251056207fc0958a570b6e448a17ec12b073d03462d9878307aa1d7c37286dd0e8e06ec3ad83ef0dc6511406895ea856304ac12881eb05fa27bc15885b716c65f2217ed7e914a90ac609580ad2bd648ac04d87832b3e198c2d983d50ebe1b94366810b0e8e06ec04095930d0e1f6c32c80d107560fbc158853f145228d41ab838884a302b409589ef07620ad40f585c904a20f74bfc8833106e20e48e588a310b632446df84570dee28cc1b782fd2efe295cbb98dc085fb0f54373950d05fa1cda128c2b503d6094452c475d8cde2d9a37ec8871772355451343b182560ec452995f514c10ec629f8a552bea2992095c3b1025627f216dc82b0df904ae1d8976d204204ac1d882352eee08d43c182c301b21d64783412b876227f41d8976d015a583c8918a471492302c520858d0b9644d443f8a1123961d744f7956307ae0f84518836f0e2a04ac16d889c8ebb302c73843b18eba1df43bd83b12eda28245df83b10eba1df43bd8a09015a04c444091cf17721b34ac49315140a15144ff477d815a0ec43ae8c0b01024de45058a090b760f742c88abe8ebb0ec4bb680ad0eba1df444487b51102473c04089f914060ebc6ac87a314121c2c4fb477d904e280a3aec3b1010227e45018a0b0cab0ebc2c68a4c876302b4bb686550b72448c1d882b513e6302c8e184d114c208d450b4655aeda19542c685b90b9622048e7900a8cab5db405682b507621634bdd870f116e19544fa470f8a7e27ba374c4af0a15152e62696ce89131a546ab4381955e287a0f1cb5717b62b92056c0ad0702078a11ec235167d078e4b980ad847a02b40f1854a815b02b406c8489047a078c2c98d6b03c636a450582bb010227e42c983ff046a426c2dc96ef2fa51226b0d823c85a7057c169423d8912583411e448989121c3a217c53f12f108f64bb8d9712d502b6b06823d015a16e44b985930b9622043f29611085e2f9457140ad847a5834056960d0a97164c3528b46885f02042a5423d847a0e044b9823d847a583424485930102586c4fc91b51e7622044fb87e52dca5ea4501809b085d1226b06896b0b7213442b0823512d908f611e89730703586c4fe423dac1a122438783b30b2606dc04086e90b72172c44088890fca1ed41c091b32f525eec11e809b2ede10be4e2842e8e1f58344c08ab112d51226b0684890b26020437485b90eba172a244d60d010212243be86e8883b06fc20e46db8e1e1b6a056c77f01021df4056442f885e46d2402ca250a8a28aa3bfc5930b1e25da217c8890f6a220404089f912d608744ea89fb1416473c3f285a90ef61c3c50486db078210bc66b40ad93f2289c056896e8efb25ac8da8ab10efa2602158c2b119191d7644088890f6a1d723bec96b110222248e787b52076087443d89710eb625b23aec7e5036e5b940e497ed140608f453046e993f22ac451746e1829206f49ae46db86de5d841f582db002d17b64d3961d15a510762d48589091a1fda1dbc5ed0b9508f61db874107ba107411e8ac889af3fac26b469f9fae14748b44135826a10bc287469d8cc6227a114c3af04510ade15b8bc68bc30f6455f4565ac362bda2a5d61b15a113a64e38c9113650dc664891bf043908a61ab883a83db1a440be4081810207b42c682290aca34740f38900845307b42c591ef0b1a164c5fe897883db02040f68229266d0a3e2f08ae8845307b404082292bda3474a5d839f06e20a3c4f084e901cd0a3ea5d95c12d7e5ee40978375051e1a7461f44e98a7e280caf18a5e873f07ac51f437184520204a5d95ed03da17243cb868909b6465c0f58a470cde27f2114c1ed2c1a02020f6c1ed0f6e0f9c04083c3196e270c0dd8373247a2e5c991840d20ae414415383bf0cde245c46088c9239620241b889ef19220e7c27482cd0e3a2fac114439f83ce23ea1b8c9171192202433789c30276490c04d88bd070633a2156c53f14c107b60f68565025e52ec8c1809b172e0dc44f08d7d055a28021b8c565172e52ec097918323de15b42b781ed06e20f0c1f39323051e152cb5a82a7036626541cf939101ae0a94347869f02fb0efc0be469f941627ec50083e1172519eeb0c89808acb5e7c040424783c225aa0f6c1ed297657b452b8a0923de15b42b7812f23060dc41e18b9714d216ec48c82b917e227841f3828f0a965ad451c81b3132a0e7c1f0939101ae5c0c44f41ed86e2020436d90a283730fa46a3878706e25b4c4e14081827a06e42c580811a2e091a040c1b90b1a164c2c5808101ce16dc4f0813d03da)))) (q (q (ReplayFast.packedGroup 6 0xbf449940e78122027451140d181a213444f040d181220274068822f14450346048809d01ce16dc0e8818903fe1b745238a2306ea172c440821301a247b44b9421381ce16dc04e81d1012206240ff85cb10fe217c4f08d05147d07fe2c881b9129d07463c1809d0425039e048809d01ce337c056892e81a302441be86dc812302440bc80d1013a1724476809103a23fbc6cc41d181a225a20e3c5b703e90246068809d0b9225f404840b5819e25b2048c1c70e9a024466f87ea8123071c05a80d10b6e07fc2db8591075e03440e885cb110222248e787b50ea61d5410e86cd0cc607d4056853f0b6e03442e4897912e22f744bb813501221b6a0e8c5b70b220ebc2e582bb181a07420ffc8dd03eb164415d8c0d0b95078e2f0897083a30e144b641c793e6043604e87830f324b9c11a8f90820f3c944bf40b5813a02d466f80ad11f902d6083853f077616442db80d1013a1724086897314822efc2d481c6812302d404896e8838f357444086630fca0f040e4857f17bd04362db81f4820f02740838a470b9208f2083c09d148e02743c18f9112aa39c2068c1e303fe034404e8107015a4cdc08687eb06ba0aec56c83fe821b027406881e303fe041c08680ad03761d1c48385470a9e27bc52785c70e1a4a84b5584b51b3d0436056933708e2071c08690a711fd041e0f181ff01a20ebc16c809d000a0f448de8cdb13de11c42db8209050616442e588811112473c3da87530d9a07443d1877b0cb202c49bd83450db6041a141c09d03c60f44104800513de16dc8de847119b607fc06883af2efe241c54a8abf0ef6287418e80b10db508260ea933683c702740f18005015a4cdc0ee80d105060adc2c887eb0a9a0d744298a0283c702744f781e304120df499b420993de078c0688283055614fc10487eb014a280a155c9ef03c60a0c15542b78fd6282481c835d056d0a0e04e87830e160a0a1c2c3db157d0aae15580ad12c50aae4f78209a37a078e06881eb0b6e03441d781e3041214fc32442098b6e2d942e5887f075e295c52f8abf090a0e1410441e38b922cfa068c09d01a2078c00280ad266d078e04e89ef01a24cdc05692631ce103460dd874703c603442e3870d03ba139c95084b5091a498440184b724b5034604e80d103c607fc1558387237a291c89189fc8557027406881e303fe02b460782aa870f11c44a38bdd129d0aae52381f597ba28fa0f1c09d03ea0aac00297a103c646d444091cf1ab2291a155c09d03ea0aac4f791bd0a7e078a1bed1bd01590aae04e82d92f42077406885cb1102473c5a68bdd148d0a0e9738f9083eb027438580d90f0607d2104c3870fa5077609d8005015906e6bbe97a1181e0e2a0c4c0ad010223e2086c0ad11e9028e056961b12550276051809d176602b4479409d821a02743c3818903722dcc1cf8d850581062604e878704120624238410d813a0434238878703132f14141410d813a1e1c2e48189021a4c14155410d821a077446e4189813a1e1c1e4967720de0e240c480d9110a2f3c78e42ab89b603644428f1c821b164c086809d03821d341f482ab041302743c387db03bb4c3c04e4189813a1e1c2e48bc5071217643ed410d83ba36ba04ec09d01470a8c290409d8dca23dc0c4809d0dca028c48391bd06fa2b3a051c189013a00144f785b70dca1edc404859111f2172c29f8bdd0776220448088ff1aba473c3c580bd0cc61d4c36685c901b222142b3875b09423c7204ec6e511ee1b943db880911de06241e283e91386337c2db88f911ba13942e586650cd622043f291cf0f16551c5f994f51166577420680a3013a0434367964f11f608245e64809920e1b96aad81898f160fa43f58189078e0b042074189815a5e2484a81890dc91fae0568c048fb722144d5477d8b6e16ec4b243f786ae0fda3bdc5ad2eb91d6ea9885668e1f033c50b42ab938636ac851428387920b04aa341cd819e08ac15581cd05050fde1d783f68dfb4dd492081d28dcb39dc47b46e3871e5f7a088c9490222044e0878113137d057e0af93f28dbb1edc47c46c9943a4f2450a467399e6289a32cd1a9142919268d48a528b1b0ee444093a911111296386884b0949107620e87f689bf0d9c26f42d184ce0b422b0cb271b9512ee2cb957a84a703c412944ab837a2fe2117c1790fd5041e08386c8816b02d4117447182f211c2154c4ab0c910936154824c877b36440a342dd8ada12ea143c69105b907ee014828682fb1a544d140ad83f602b40be8d0f07120ef44b58a091a122802217c5cb11021f948e7858c877b07ec04089f9015a10bc1de859302fa5d341bb8a092d8a16a43f291cf0782158446143bd83f602b40be83f30779163666b83c08ac333dc66b41fb815a05f46878389085e07ec43a906083f70e2421780ad02fa343c0fd445dac3225b2217c0ad02fa343cbcf43b18ed2477400b4247950227a20f6d221053905f60be8a0302fa02b40f683c7010227e41bb9305141616ec2178a091ab22304464904f0a7e472c4518a051f6234c44fb856107ce28042048919054e34d20f6c17d010227e42c680ad12d6091cb7287e5110214fc2e58a050b760a8c505417d82fa02b41d8930514c20e2452f903903d90ec6056817d12f258642db845d0546296a0bec3b10cb202b415c858d02fa4c1434889f48cb30e244f94561ae96) (q (ReplayFast.packedGroup 6 0x39c052854703925c4c47341c98a8a14fc07380a5015a0dbcb8981c883bb16ac37392db0dfe19dc95994a90e6e0bfc30341c987a626fc1c289ba81cf07740e485931b5e07740e485930122039c1568cdf12a2250c10e40e783ba07242c9809101ce25444b0894306ce087634d892c81cf14fc2db81dd01ce072605280911372271c16583af043a0f641ab8835102a07245a988f108e2151c2a789db068a27320e4c0a5012202b415685b70a7e2764b8a81c90139077604881dd02f211c42a3854d13de29e40fe8a6083bb02440ee82ad121107761c380910a2a16dc29f83890de60d9c0ee4389870e039e2c980ad014a024453097150b9649140734387814a02441c38b5311e211c42a3854f13b607f44e64387814a024405682ad07a614fc2a289d9139a0dbc1c2c6e725b619f433b92b329522af21c0c36d06ff3fd4042437d814a25fa1b3c0a519be151c11e81d885a325d44cd426786ba3982117c371014a19544db41f7812225820dcc0a501222602097c3c9010a0f9c05682bd1b4d039e0dc8a58814b04bc11780a501ce034c2dd8471224646f44fc40e781ce0294097822f145a099c16889ee81cf04bc11780a501cd034e0488a2e814b034c097836706fa001409780d303ee024450580a514d107de0fb8091025e11c41be80d307e605e42e4929914f24b34b4d437d84ce27ba0fbc12f03ee034c1b3d74719f507de09780911acd034e0fb85bb025e11c406985910a9a0eec2a3854f13de337c1b385cb1102473c3a986cd2d3627a21b3d1231405034e06989e72e9a27ca069c9e7025e11c42a38cdf0a9a07dc2dd85b101a61a4452f8a03146a573c15c83e10d39034e4f3812f08e2151c4f7854d02f20db4bf180d314bd0d16b55973d2d350b461ea84e7025e11c42d884b883ef07dc1338cdf0b72448c0488a0a83ef0b440488a69025e07dc23842db812229a2168c0911491099e2a3812e83ef1e4494c412f825e23ca0e8c0bd182a1a0469b412f83ee0df416d82ad04ce04bcbbf83dd0b6e30442e586f9110228e49f78a32825f0d1416d82ad010a02b413385b7045a0f440e881bb025d099e1b3834505b60f74133858f1aa60b445134267815a0ab460886f904ce28821b3c3450e8a0b6c04280ad037647c46ad4345ae260b6a097c12f06ce52b40788d76863b024451f97db24a2115a16dc37d068a0b6c18e43458b1e354c6878a3e863b0ab42db8085015a02442e5887f239632ecbed42db855a16dc04280ad05b60fec51f42fd997602b216dc2bd290d0ade0488908855b337c05642ab8b760f7404e428383fa26ea11ec0910b922b2a11acc091b31084e048856513b1082639588ac83ff337cb0d8af883bb586c49641d9839202440ee88f112ba1df41db41c98122164c2c789d2826702444e396850b26585c0e4410d8a9a25e2073c54d1451034679b8970810b034466f80e70b76021408689f722462872086c091226a164431f408581ce16ec0688cdf026607642d48085021a11744fb410d8b76024489a8bf10b26198c4b595cf079d02160688cdf03b204cc042810d13ed039e0688cdf0122282c0ff80e7070229a20ffc0910b7219ea073c091143e02160688cdf05660764042813281a307fc06886290a8e23da068c1ff03b204cc06880e7208613720ffc5b703b204cc04881ff145e020409e87ef184629a482189810b9622048e788b30d9a51ac2a28a5083ff02440ff8547121107fe04885b703b204cc2e480d11302164c2e588810fca473cbf681c90216026c0ff8a6911662f0436686632e5507fe09980e703b3076466f80ad03fe18a45818a1683ff076466f80ad012240ba0ecc1d90c5240720ecc091055904ce09981d903ef02444fa41d993c244d4bbf913517e21dfc331900c83732f944c0413381220774bec8d530b9621fc42f89e1226a341452c410d85720216ba683d501221724161929927fa4b3404240e7ae2a02b2068cc0f015902761d78abe81230344048809d03d617244be8081000a27bc1e582091ce10246048809d03d6288a068c10d01ce020409e8cdf0b6e07640688c6d0a8a172c4e588a52f2503460ec810d01a2039c09e81330e8e02041f795770312337c2db888103720aec0fb83d925c2041a0fbd1cf0fca04f41ba874701020fbcabb818907961d9451c89711c0a2ee466291b30cc619ac33283a102164e5c5ad8baf294e013c30e86bd05b5076608680d101ce04f4099874701020fbcabb818919be16dc11683cb037646f4097941f16b6570c0dc85cb0b162d940ec963304b631f20dcc881239e0aec0dc83d925c227ca0dcca33279228e2099c0e7010204f404e8cdf0b6e1724099810d0372267c8da88810fca473c4b98a4709ca2fcca7a88b30cc6026c08586cd0a7e5cac520418987960d9c1f184df059a52b43d281f68267039c040809d027a337c2db83cb237a04340dc85cb10fe220442b8a470e7e28fc33691a9090a1bc41bf87d301361dec52040e7812204cc0738189012204cc0ff8cdf0b6e084c4b78a2d09ca198c073809102663dfc2db85cb1102473c5168bb90d9a1f944b791b302162fcc04d85c90a7e5cac514421399be16dc048813303a2039a0ffc13301ce02440ff8189831227e40528a2c83ff04cc073809119be16dc8de81d1944e1f7c516413381a208d407380d1012204cc23880ad1246) (ReplayFast.packedGroup 6 0x2040518979203e034c4bb8091130202b400289ef0b6e1a4c1598fb117e2151446b866b13d2204445184250d72036405a86a71e220a0420d922f2a49034e0488ca31301029604e82fd010a02b48de9263000a27bcbf480ad24c602440518a611946285a04ec0810b9202744be4085810a02948518080814b02040f38907015a498c00297ca810b02040528085138602b4002974d04810216052808501a35e0c04040a5810217244be8081266e02760569263000a3a2a042cd390159020607380a5153e0274040813d010a15a406980d10b22039c156821d1461029604e8081027a02142b480a501a603442c882ad0b6e25cc1da81e281a30344073809d010204f40428569014a0ab42db80d301f22fd451c8a4707c2041a07cc09d027a034c07382ad0b6e298c073809d027a0ab404080850ad20c72069c085013a0204116813d0ad20f2c04885c901a61e5c6538cab1aed0346073809d027a0ab404080850ad202944bf897301a62fd41ee877f01a1039e0dc80e70e9a0274040813d010a15a42e482ad0b6e02443cb8ca7195647c45248c1b1e49039e04e808101ce2fd416d40e78372164c04e813d055a16dc04080850ad2024452c8a4919fa172a069c7450956062204ec11f01a603e408685db0b7604bc2c880e7013a029443a85cb09ca248c56a88810cc61f948e794f517e622cc085809b0d9a5ae4212854f0bd9047e06980f9021a176c097809d19be157408f8932825f04bc08680e7013a021405682ad000a0f1415e85b701f248744028881038e19ca097c0d3025e027454f8a22825f043404e80a5183e2692069c09d01a5043604e8a2d01ce5d3408680e7013a04bc09981c9097e076466f823d0a8e24da099c091165e24e4238854f0a8e2c7c0fe8b2c825f043404e812f02760ab42db859301ce172c43f8133110104be15685b7015a04342c980e7013a585c09741d9953e2b420e4c471153e24ba09dca9f162d04ce42f91cb055a16dc0568593013a08f454f81e9162104be0488b2f163231d411e8b24821b039c04e80a5135e5d3404e80a501ce043447184710a9e151c37389a72d3626b2086c0a5013a269404889b101ce02b411e8d131351039e07385bb013a03e4514809d0a9a14fc1568cdf2c32248a07cc09d014a25ba073c091013a2cac073854d1271039e04e80911656028e29f82ac813b027407380f9021a04bc051813313de04ec2d4895b17c104ee0998cdf243e08d4b0d8928826715142a385bb023e07240998875124d047e2a285470b2616ec042813b02662a7c08f8944826716a42c98132827714542c985bb010a172454f811f1295028e2c9813b19be36bc051413b8a8e164c2dd80852c322a7c495894f0b960af41e2887f23963244aa08940825f043407c85bb01ce02741be83bb025e337c4f780a5027615340ec81dd0a9e448c4cb41dd8b225a6c36692570ea5076605282d08277029489188e0825f151c2c885bb014a448c15588e10b96239c43f838123963244472410d81ce11c447940f981ce02740528091025e03e4086921f0276337c4f78213066a586c577413b8b2602442db85470a8a25844ab85a90265043604889670a8e07fa07cc12f014a02445a988f113ba151c2a78591077627bc4e6969b0d9a219c79c40e7815a039c1bb837e81cf027407380f9021a04ec3e082ad0a8a0bfc0e38a3c82772a7c523410d81f2039c2c982ad0b6e02b404e8085021a047c04e80e701f2043415685b7014a02442e4879702760f742c68c6c827717ec2c982ad0b6e02442e485cb10fe22048e596ef02d20dbcb1b410d8bf6295a07cc0e70b260ab42db80ad010a043408f810d01f2039c15685450b6e024409d81c703ea2d2a0e3c5a90b260ab42db81328277043407382ad0a7e16dc04881f516b104ce212842e821b027416d40f981ce0ee42c982ad0b6e02b404e80a5010a03e40868133023f0af41e28258821b071c15640f9814a0244b0b80f881cf02b404e8085037232ec1be80910b921e5c1dd85910556164415685b7014a02442e5887f1102472c8e784e90ea60dbc36695fd2429027604e87910792039cba6810d03b2337c26781dd027616bc3af86cd03ee36642a687e7102e047c55141f7856e16ecb0c890a83bb172448e41d98b6e151c29f81f70bf625645e281c98a8e14fcb0c8928821b0274ba680e7021904be052847103b1039e097809d81ce077454f81dd01ce072404e83af0b76029413387a6813b02b41568da906e20f742dd80a5045e5c543c0809c83bb072407385bb03ba164c14183670dce0e1466f89ef15be5a6c1a2854f2c322b821c2c547043a24ea141c0e7039207742c980ad055a0a0cb8a831c85070ab429f8b35043b0f8479b41dd814a07744738547043907760528091015a0ab429f84e9137e2364b8a885b08ae26f20e4c0e703922a7c0ee81c9010a0fac07385bb014a0d9c2d586e7070a0e1c4f78adf0e2a139c1418ab2870f151c1a2438581ce16ec0e481dd06ce337c11e85470bf6251a1b3c5c9129600141a2854d2c322b921a2d619124907760e480e71b5202b41b782ad0a8a0f4c0ee82ff9ce20ab210ec21d1381072604283eb014a072415689ef027616bc38a810d09ce2acc3738283ad363d0c456803f286e05049d79458821b029408680a511b9087609d88e70a9a153c14189be8393))) (q (ReplayFast.packedGroup 6 0x5a209dcb3903b25d4c573412f825e2d7a065c0a50f1e028c53680811852498c065813b00ba01640aa8c1b13ea057c347829f054e08a451c82b102c71f3451a415f93e60ebc15d91eb04522a820aac0a5197a026c931878f014629b45248a47077604f446091cb192205a4205849a827b5c445a6413b814a498c06586bb185202043c780a314da06c4034813d075e04ec15389f50452055451991d10c8e091a0aacb3d0a822d0209dcc1b075e05341f6868f027616fc3b688d5103621dc15d89f323d62a8209ec0a5185206c4034926301961aec3c7813d054e291c1dd81550c8e4744554415595022a9a09ec0a518520184040822d01465a641f683d70d1e04f209dca69075e0aec09d413d814a498c3c78a6d149216fc3b688d3239e2d34b88812d969215045ab40cb814a330c9318c29014629b428a807b036201a409e81550c9a344428a80a514da028c9318cc3185201ec0d88069027a055432380810f1e0f440338d9d01960a9c03085a7197a004c11681bb0b9a04b41eb828713e905560f8847e827b1ca44e7412d854a51a4911905f24420b5cb9794031579032e116826b2e620fb2051c0a50b4e0dbc0658c1d0bae15dc09681310146498caff850b03665afc046412d814a032c60e85790bae0dbc2d38081027a46f4ba595e9152e0b1c09695bb036606c436987e9273a580c261413d814a032c2eb836f010229b42d39549039a01cc07382c702aa077416386fd027a0f744f982bb210a439c7538d1b047e277a0aac36f07d65afc9968c7d0536488c910876b0dea088c39a83470361039e04083eb2b260b1c26340cb814a1e3c06595ff013607541d680a3199d032e052878f06de169c04085150376039c8de974b01960b1c096879f2b7606cc0d881630da649e4ac0814b038d04b61b78a6d032a04b40dc83912329032e05280e7237a07242df878f06de02041f584d302be08cc059936b24d64654065838f058e05546de81a3069a1bdcac588d3239e27cc6ac89ec82ab291c9ad89fc81cf02943c78a6d0b4e020407384d902aa01cc163812d2eb24d24add8dbc825b0dbc1f5819505360a84911922125a61bd439b8347035a06c4096808282ab039c0e485bf014a1e3c1b7808107d60f441168c29197a085c0b19761013606c437b890d00b20a9c152868f0ece234c8e78155075e333a0aacb4d148e0eec8f540e7839216fc052878f06de02041f58a6d0b4e14540dd81cd0d1201cc0f0926b232a04b4090838f072a0ec43d286fd058e055493c81e31b7a068c1a686f703ba562c46991cf13e6356407382bb16ee4bc20f1c78f0b9a1624adb84f10d861cdc32381dd07ba0aec143415587d6026414d82a10cb605520f0c0a50b4e02041b781cd00e61e3c34481c90b7e0fac536851503765ee4b5f932d058e31f414d868f2446417c910931909e21d2c2c485cd03ba0f743b688d3239e27cc6ac80e70576441a0eeca47147e20c44fe41d995ce19c45a741cd985232f466180b100260ec20e4c0a514da27d20e3c5cd19f2523cadb891f09e106e6ba580b9010604840d9419587d6085c9f187a482bf5d2c35183b10aee04840af41898f1e29b409ec11f14d104ee8f5809c82670eac7ba8db324460cf208dcc1b1476282c15a811a825f2ba44188b50823f35d452c411b87760fe4798856305bd041e15d82288103020405295ef141a041c05295ef0102046c8de8863144d046e08380a52bde02046ca89f8821b1e3c3294107814a29b4af78081145d03e6b30875281cf19bc3368af081a70e34a11407988a201e204eca530a82292a040c09d07e602043a682d901a604c407c8a6d24d6498c650809b2ede0b0c0738a1f13ee08a43378a0f06de028c0d986c90d1200bc10288cc81cf04c4935809b14da498c0838a6d24c60eec08682292c76234c46d87b50eae314c07380a313f504360ca8a0a820f1cfc95a8c7b1e5a20cc41a91cb049a58ec50540f9800a04c41f983bb2a5e286c15792632bfe281c161809b045619bcb51891105d230cc12740d3813a02040528a6d01a6287c2a58a1681a702741578081014a29b41f983bb01a60b0c06c86950d4e313a073c0e72c7632044698c531401039e50595e314b1034e8de89f51cea27aa051c13124d60dbc05140d18f9a2982051c2d311d206b204ec081013a028c50883c71a1e1e3450b8a1f1ab2574c46083d72b19028e04e80a301a21e341e3808107761cfc41687952ba61efc1b583d701b21a5406980cf0235034e5058a3b05960732068d1bd0f1a02041dd882d0b6a27d4bb289ea8147027404083bb14da29242df80a32eca28fa056c66f0cda2b8a04ec0050102291450d8d0f260a297453396831ab102064f9808107e60f5404e80ad232a29b415d878f183a567c3df974909124462056c0051435027604080a5015a0f548ca83f3013902b604080a507aa46541f982af0f1e567c5369749183a1efc06c8afb09123c1204ec78f2b3e5d2460e87bf101d0206040809d13e5029600289f0814746f4bbb82c30eca03643538691014502060408085148e48ac3c7959f2e92284434982b3183a1efc06c80a38eb23c12048cf7507e1020604080910102027669c94ae81234c145344081800a02040428785149102160028a4481032d745368b5e800b02040f5800503c20202002c0d1010a027405280ad1976) (q (ReplayFast.packedGroup 6 0x7fe3918bd883ef0f9c1e182cd17ce0c3a0fac0811d1a27ba06fcaff1bf23a3c06f8eee83e307c40d081991b9107c66ef81971e4d029e4ce80a713a5066e0cd86710eb907ae48c8bec817707c41c983e7081207c4063866303d60e941c981f5184a5fac13585df126a5fac05d80c70cc60e941c9826b037a06ec2c196f70142050428881f703fb253446f41f7818e30d43598c4283eb07c40dd922d2f9e089a0f8c57d0aea02945d38795057a0e4c3a841eb87260f9c0f4d5d30149079e1d180f10619063e7ab9019031e38820f1c1e3033a067c28d8e2a83c7067c0ce8e3283c311e426c41dd88ee4c220ecc199038d075619086bd0fc21c0400088b910da4c920e6c45f247220f20e4c51d208100160028486838f001486d41c1800a154a0dcc0050aa906560028558831300142a84169800a156a0b1cc650a3a357a0aad0c10a3a3e8209ec059286504ee4c081df149104be61d8dfe824318bc13240b38b4e47bc059411f8b861a8a083c5a50f1e1742055c64b0c9a041c62c80ab025e04343b0811f058e5ddc062875901b239cc0908988825f193408389e10156316453689e725ae0a8c34789ef12d227ac4f9859f0152033c2de954f0cda3212096c66d1471048605380a914e5047e3c485c5021a341cac9871f0ef102ae536864d020e1e241f982c5057602ac0968ea681570aec62c864b0c8e047c4c680ab0242260a096cc59023e0aec325864714da26340628121821a5d6c4c9411f8c9a041c1f982c509aa1e2462c864b023e077c0e082bb1d4e0314086812102ba5b84580412187662ae457e953717e5047e326810709aa31641d9864703be02a415d8afd15060ff441b88a32361041e3c48107023504362d2810c82370fbc84f41078e0a57ca07ccdef1f0206c4073c18b11e5034e2d3928481a31c9c84140cb9d8a11bcbf040b3810227bc04e80d3010a032c05980a50b8629b43518db1144603445728ae7189a0a3a068c085010227bc05285c30d4636c453680d30196291c51896fd149102ce098958909ce0754aff96ab01ce0e3c05980d1034e57843fb8721118d032e00280cb1489021604e808501a60772042c0d3010227bc2d98a370109034e04e808113de02942e185a70baa1e3c9be8a6d01f21a8c6d88c1b01a60aec0838a09140627e444889fa820f041cafc8c1b145e29844488a3a820f306c5348a2d092a28e2069c4e701a503e604e808113de02942e185a70baa1e3c53682bb01f228245008ce7141503e607c95f9023d03e652b95f514d1039eba581ab27d202cc69e40d18b5a04c427395ff0d96368c69881ad02ca02e2051c4af29e1027604089ef198646f405285a726fa30a400880130b8617546a584d88103001404095ef13e1020604080a52baa027405280a3237a032c5368a23145a28bcafc89f881971e3c69040a3813a032c05180a5197a026c536809d144e28bc42a8a2c819702943c780cb01ce046a065c78f100e30a4aa4807b01f1028e51689f91062289a04ec0a5010257540528a6d0146027460e85d70aee032c8de95e901a604ec08380d081a7169c09886e92bfd032e05285a7014602040658073027a0294051809d0196046c0698a6d02420342065c0d3013a0294aa480a314da30a465e926300f6026c07c812d0195034e05285a7014602040698073025e04f60ea95ff071a5afc163974e825f0294051809d01a6046c536812e82370204915959f2b26107cb5f8ac7058e0c42069c09d014a55240518a6d185232f4931807b013603e40698a4881f3169c08685031391027605180a514da169c3c7809d237a04f409895ff02be1b3439581ad029a046c07c81891676055207cc0a514da028c3c7809d237a04f40ea83ad2bfe169c098815f0d9a1cac0d681b300b602e427583950376142c25b85b50236098c2578087093a0534394871d148e28c416586f9192203e43d488d50abe0b944f487af0a4a11647b9411b949229a451d83570235057ea31850f0aee12bc2e9413d814a02748de878f014629b4068813d020f06240838155abf227ea09ec0a514da028c3c7809d237a04ee0688a47146232441f088d3239e3564b7d8ae481a32924065cc1b14d228ec15d835701a1027605180a50b4e020404e872b019601cc163813b02620754aff850f071a5afc01d93492d2904ee052809d06aa1e3c0518a6d13ea04f44f98107027504f60528a6d01461e3c09780cb814a1e3c0518a6d197a498c04d812d019504ee60d82bb02c504b606981218d22057a069ca47027a23048e5885502d1032e05285a707a210040859263013a0d543c780a314da292460d8a69019612ec53040cb96860aec3e6409d814a1e3c05185150196034c09d8155025a0ebc0c4810713d227ec04e8121146906260838a38825b04b409e88c1239632445988541166904ee09895ff2d7e04ea0aac0a50196062209dd26b035a5ee40bb4121882e02ac24d40d3814a169c04080cb00e61e3c0518a6d032a04bc163813b024201ec0af868f02aa0a7c069829c82ab089434b85eb0bc6190c17d4121810206cc0d881210a2a057c0bb868f07d904ee0528a6d01461e3c06580810b4e01cc0ca812f023e1a245a28af916ce2db41ab80ab0ce2138c2ca85bd090a34b46949508825f04bc09d8155242e04f20cac1d52bfe58a41c696bf26920b520aac28f1062) (ReplayFast.packedGroup 6 0x77c4b7897f0da225e220bc41712e510be8b38365229510662d086ea86e3425c1b2908e85ab14d42b7959b297906d62e18287036a08f2114c57106e1057e05280b30352057c1aa836f06ea0b520afc15f014a02cc0d381a906aa0dbc1ba8229156a2b6c20c42298b46567409d920113de4e6c1d680ef1d06147c75d87251d7903be07080ef1d9a070c4b98971045225ba210c1df1481107e28e851b1fc91076876836521f1106e1f990e882bf02942d180b303520d541b7837505aa466c3ea815f0baa175c2bb84af0a1610620afc3550b461cac0af841885ab134c54b82d50f1e10664b4841783be29045238a3119a2288a059c0b3014907260e48f88838311440e0419588a20652205c45108410626228818882d311440b4440988a210fa1fdc54913d10fe62a089e887e711644f4436588a627a210fc365043d08c61d3823085670ab41594073845a01ca1f8c59b174508d60318234874b18dc1d243ed8a561b1a0f3c39503cd077630581dc87d3432405243b7801624821c6c84128390c561ae835b15150c0e2d3926b006247a216ed39b282a045216ac2872d510ade3058f1a85472d549b84063814a38e471b878900c61c34ad494bd253e0b6c6d6806925121cc455a8efa80c7018c052421d8dda2d820eac3b705a9063e9d684e712bd056e7fc900703aa4172031c5c70e1a1e2426a80631b3602ac0ad85d1070a129416e415b8e1a1e240318d9b0156582c26c40638f12582c38682a30f1238e45e48397071a0b141cc8e372192018c0c787310e721bb40ad9367238a5dda0c7c0ab0c66193c376860c80c708745e48399071a0e5c71c8e37219213543c485c70e1a0adc18a830d0dda1cb41ba936700c623cc8e2818f134207ac7ab80092176443c877862f2725063e0f5818e856f2f241c683971c6e1e24386815b2d1a0adc39c415b8f120c0c39880ab02b50f868268f1901ca394a1edc4e7096a4eb40b0841c87b3077c677897687af1c1c6bf42778a3a146c7d9425da3023f4429c851f13dd07de7d7851f220105b62d1826d2ffe13020a7c65f0b11046607e816d0e2a4d5207ac0f5117e04640a7817388fe0b442698b9a829f1e5407e8feb00d21ce41bb8b2882331e5439d837706da0dcc1d0817281eb02ac0a781f701ea4d14239846d03ea1c7c3ca9805259209dc38f8727117e0974ae3980b07ce2a1c06c86a702310976393871f117e03f41b08149006e5d641ec8cb30d4e0f8c1ee8ee51de63ba476f81431b85094ebac83d881eb1934393871f01561e541d080f50e2a0d0c9598b5507ca03f40a083c3222a0c3ca74825d1966094c353858726a503d61d0879502e605c443e85a1174211cc07a43a19d1a08ac0b841f783ee0ddc1b683730e5a05cc74683d682e705140b985a1121d07de0a7879507c20f9cad28cb3018a1cd445f864b01fa07dc6d583db2eb232cc1f395a507b107de3ca814f07c20f9cad283d707d203240a7879507c232cc1f395a507ae0fa40a290c90d122da439a85c32a0e002cbac938b074231040fb92190b0615d42c388c487d32e84236852e8743192c32688412e364ae41a58d83028a5c341d0833d0cb651221ebcb5507ad0f8e06789e087c31e5445f80ab01fa175c208846d0d4e0b041e2953d01b20b6c4f78177023200dc1eb808114f90b6e2e182da823304641eec4891af505f6348817c87b71e5496483e71fea57446d595d3018a1a2491f8391286a1b7c2bc866127c20f6634481eb0d4a2bfc74743d781fa05c41158b830281066e3488ac080ef01dc4f440a78d12066c7478d51014d0f56276871725de584c2468db487a724149be43cf8c8a01ac2e1844e814f029c57a43c1889245e40d8898a83e306cc0ba88f28307060c0c681f086ff06ac1bf43b783420eda1dfc3bf0302065c6f143bf9e52062c6e84115822a120c4f443b7831a378a1d8c57f09de2c7400b41998332068479e8d231bfd0eb621e89e8874b11b4768411182f20442168c48105a227a21cfc6bd03f50e4e03494748717105c4f443898e2a0b3439c8cb12f4a4dba1c3d7172e3d0e162b793028707170c5e543819c26147c6ed437f849e23ca1beca9b06ba2aaa1b8c5790ba9041e26c810686cf10d498f843286af01fc044805f08f50d1e8f1861527564b2c2458434843f0b341f2821e868b077c4b54097812e0eaa19ac1b70152202c671431d8b42522ca1a43118ce2266217fc8412889029e11c80a682f70bfc3e2411382f63d82088c1110226269217fccad007e5d9a17ece630d5a399a16fc84d2331075631781d485b742842ea41cd89ee073216bcea103863d42083c5c3020d0b567dc818b1c590b0e16186a685a3391c232845b22c10b0ea0082b78156515215ac19f1c610abe1578489056737ec0c58f8c855f1224156c19d030e379a14ec29d09120aae7c6818d20590a76244828f833e061c7de42878ade533a141c41922550a0614091730a3e3f3a140c51b0a3a3f72133c38d2c29098e71a8a5484b31cd4509873a849f2c9c12740f981f206340d08dd6849f15840cb81811bad0936348869516090906395943484630e94118423f8ae24ef211ecdad26f9001e00395ac846b111ca9d863d063508be2e2866884570f1c498422389ce13bc0a3421d8dde5d9a109d0c92c12051a102d35b0d22170433783bf01c2227c35b83832d8d))))) (q (q (q (ReplayFast.packedGroup 6 0x3e540c580cf2106001483b84b30a2641d2067c723210900e613f8e010072148c83d84b320ea033c28990768073006c7ca827f1c02033c83b818b01a209fc70080391e7e033c83b801b1f2a062c83d81c7098241d201cc0cf20ee09fc700801b1f2a062c01c907b0a46021c233907508c641a40358645182e23ca01cc0cf20ee09fc700801b1f2a062c62b8caf048a12cc167808720ea182c01c803f09424204a7e843720d213cc282852d2106505c35e862f065606e41718700848b033c83b827f1c02006c7ca818b01a311a483a84a50489033e13f8e0100363e54023818b08aa14740028195210621a497d84090c46033a00dc27f1c02006c0d080d120e5006e13f8e0109a241dc00d88f284a3134c05240d184fe38042689077009612fc83a84b3097241ec40090690c620344204884f04a21272068c4d120ee12e483d851b01a1134613f8e01097e41d425984b920f6131e2368086897f12e483d827f1c0212fc25c907b08e6021a25fc45529de41da128c27f04a2380225cc27f1c02148c32384bf20ea11fc26393931e7e12e4834825108c512e613f8e01097241cc0d0924711e6059c92a44b984fe12e470044c78c8e09fc700852308fe18847f59082897f09fc7008523097e131683b84c188ce021a25cc1a5097112fe13f8e01003612e612888f2893b49ec0ca427f84fe021a24ad6dd262d09fe13f847908de11d483d907720ea125483981d91e7e127428e88bf1f29127613f847920f61254839847520ea11bc83b8623093a549483481d91e7e00c49d388bf02f23e540ca80550971127613f849520e6225c93d84bf032912562628f3f04fe11bc83b849d098209fc237907701de131424a8f3e8983145428e84c0898b03bc26288f2893b03bc479849d1e7e13160c98fec893b09fc2379077093a03bc24ac47920f6188c23a907500624e9c83480570812213c93d818909e613d424a44c197163e5224ec51b0a3a12748414495a1020c14692427f892a41dc1f9907b210a09fc397907284ff125483b83f320f60d9483a860b210a1c8c8418087006a4824834863100ae0c8426082152b76515413f8ef88983125483b83f320f60d9483a90850e46420c28d81dd09e61ff493d81b9097f067c7f644b78b864a8224ad45d010e31a483f863720f6330483a8bbd0d5a41f2128c19d1fd9006e00d8454819f1c9c83d401b810e12dc83a8473097e14747ca8495009601bc0bc907b0c46130444d9069098a224c44c86a9272a084403c801b019e3a541288ef8898b229ca1f9080898312fc28e8f95092a069479f907b113641a426293951132229c3909080897f125425b9075009601bc0bc84bf08e612ea25fd08508761c8c16844bba0f6188c0ca84b9a8da102224ac179092912de0bc8495087601bc20a847f02f21c7c84084a589ea350c91b8168893b0cfc7ca4495800a420a246c27d06565062167c523096641ec15b907485070b3c28e828288ef170c2d085d509ce5d9c28586150e561c740f88aa508ed121e6f7818b1f01120e027819d030e37a220fcee32c99097620f825c86af0d5c08a4477886a4e7436581f088bf169c04094bd13dd116e8b183652291114e354843d912659121c5c3c506d508f629c846f047906a62eb943508ea15dca2740ef86ee117c07780a5034e0dbc1c58035035210cc21b85a30bce178cace945d05aa1c6c22c41a981de02940d381a915b64e6c4f788a90e4a10f21c5c0a503520e2c077845f08b606a4229872b08e31d3c4f64465853e59343bb946888bf02940d4817901de116c22f872b034e057c4f78725115211ac287836f009e1e244f383750e9e147c51a8a291676298222fc5d720b63cf423a81c7207911764b98a3f198e291a0dec1bf037a1da222dc0a508b611e4a44445b81de02940d3872f0e4e116c2ea8dad064a116222dc5c3282a116645489ee88af1c942ea4447888e41041b2903688a740f4660905a88a300d41b3444787e63304819443d8e420c2220bc51f1f110cd636c899282bf045c2e182d5187211bc14341178b86175c2ea846f2c0d03be059896901de01ec0af80b3014a06a42238117066a16841c5808d0bae0a1c360433583be026c19a89ef082e2ad4523441781360cd44f7885500c604ea19ac42103be0cd41ba8a22866b16f424284e303be16740db8599066a1f8c52387d30f0a1d0409d43b98b86023423583b8822f069c05280ef022e11ac03d808d050e318c4f7815f088e02a475a851d1d09045e05281a9022e10841c5c5a10879045e1c5815f088e077c054811687730a1c29a411786aa0dbc1ba8a3114460b2c1dc81170b321f9c27a94f68717057c22381a908a503be0af81a901de017c0418035005e1144223841708420e2c229c37508a602a473d4453822e077c511441781de017c0418035014a06a42d084170d951146059896881df02cc05281a701de114c228897888a71084228c3f905aa27ba223c1df147d10fe7b281c31d610b562e182d481df02940d485a101de10f628584178a1e15dc39585d481df02942d0841702be02cc0d381a9006a0d9c681808d2b7610644f78a7d0aee17541b783752b3a1c94140813b07e603bc75d851f1d05105e0af80a503520a1c20b842f806a10642194417814a0a1c0d4944f014a175c05984170e5610ba20bc3750bae0d541b7878f082e) (q (ReplayFast.packedGroup 6 0x10ac13885ef01622f5c30e8db5088a27bc34582c904ca614a164c19d02b1099613286030e66362a156cd83056d0a4e05280a1237a06ec11683eb07a221842ed83ab06660cc42f382930c224d9c912826119790a4e052822d07a206ec19983eb07560cc43fc82c909fe02845cd810b10c2027413882ad0e5e0a4c04484d90f9e0b42149c0a107a208b413882ad08560a4c2f742ad814a1cc4a8985d685270294328842b01420f441168271013609ac2ed87f913de027447983550b4e06ec397829311a211d42e688a904ba0a042419627055a17d435e861f111610f2149c0a50ca20a9c3fc89ef014223cc11c823f26a60a4c27487b109060f8404382ef03ca291c2d78a3e85df18842fc89e72c8a0ffc44a8835251e223440a82ef03dd179e05287f913de2e6c1e881bb0bc617a421a8d830e6224f496e80b117ae111424885050b9a13a22f0c0b719790d261798ea307460d2225ece031c1a38ac71984bd1c51177e24383e53021176e57580a48997017c02d959a88070eb487c42f59f72067c7c342cba946132a15fc0a106c2045215ac00b280d0956165876e84570034005802f1005084e29190f883eb0a240a7d2952c89051e03981f50b9604ce47980ff87f627ba039c0a503ea23cc2d3878d04260f1c03982bd01fe170c2ea86a70912101c0a782bf026503fe052919f00e6095415e81f511e64fdc01b878d04260f1c0dd82b5080e100c60e857b05ea4f5c3d5814701fe0cc40b840ff8bae1e3424486a727ee0acc23a9805045603fa039c0a5045601ca15ac6a70912053c07e931702670ad46fd407385820f9c05293f7233e00dc2d3878d078e06ec2ec95a5152e30749a497b92d7e01cc2bd82f5026517663ca80a48b973a3405245c99bae063424345bb8d4e1a240f584891b25167e5c2819f172907d60fa80a489a7068cb6b406580ca49e2109c0a5042607d447942139d1a4d14115817902e21e3403783c704261e542078c1d07ce1efc157421380ee134c2dd822b02f205c410985a700de0f1c20385c92a0a07ac34494230b3e03940c58f8a8b9305e40b8878d0b8f1a9c15745bb845605e40b883e48b73068464143e5833a01bc0d08486842702943c8845f07ca57acb12922b0bae57a4bdc821287cb1e4405293f70f1a027447989531b0a1044bfd967d07ca1a9c3ff85c313de05c4b048d2509c70acc2a1819a83ef22a40fb80e909c516de3f880788b6b148c70e458786d64e8454745218a4612cc8aa42cda4421aba161cd710a462e7a13cc29f04f22a0c53f8a892bea29aa09fc70906da0f943ca83c30dde0b3488a89130a4204fc5c1873b061e1c4c676925d29aa0a3c9598cb30b0e0b0c9a9438d9fa6147c8c242ab87ea44b20f7c5f903dd0a3eade838c829f0a3c1554097812e053a2d9d6cf0d22233a2d8c0a501a6049c09c95ef11e607942d88213148d16c605295ef11e6079451f83cd232a026c2d385afab3a21545244277a5660d4a0fbc27703ed0c5618a83588b5b07ac80c45ab894200fc28297a282df29f4b8b816e8b533a1c0c68eac823718cc32792d325b20b8408d459f9dde061c76b459da73651742f183d28b3744842598e2e8b3343d41b2910289831304259845520651656190804e884700b421145938b26115425991448b2739441b28e448b23164472083651c99164622a84b322811236317848c8b1f50c4a9d458d896637122c1c5cf0fb115f61b2917c8ae318bc313862d219d046eb6c811b280115a678d85050a93178c2a480110895159e2a391c28acb284c0c7456380d24d540ba448182f23c846fc812903423c0c815872f090115864f3959113e9157e27c8f6a8abb44fc22a8e3e88ef170c23b95a909ce069461c45598ab20fcc2918e4a8ab7170c92380d718c5156672d845522d915562aa8e3d1982396a2aac4b30a46454204bc0970b11154e2a98e4b06ca38f22a9c4b308aa44f22a8d2890a9f1c8c299454da4420a922a5d18707e6458a2a4c5e5085a1242188c31112d5151e1d986d68a8b0fcc6f94541a29e12cc72c44db89b637da29fc1670a4b1c546d6452186d21bbcb994199833240c2288cebf2099127e1d6916485e708b41f591f10cad02ee15e83e7045a0f1424f8c7d01765d64905826905e6557220ec4a10a09106e20e8cc10835007633a801c8a1747dc03c40278bee009c20544f187d608b4b3a44ed8b865f92274c69f0a3e146c7e644e389c6139628f851b1da9138e78b851d1db50d669ac8a9d06b22a3226fc49d0111137672e8cc11c89136e6608df089a313447868cc11e2513461b283f31e1d131e72e83f31ca113161d689ee898337cc1b28df0893b127401c44bf81de561a25dc4b91d6e0d9475844b987e63304757449dab9a0292210c08113dd00ee01d84af26650b8e2108978817f08cc11680be859f394428d8e6a84ff1a4455542458f12046a067c447007e33c2023c3651c8500e615d89e6804321b4438401b84fe380400d8f950316011c01c9073019e41ec291802106320c7c834924720ee147425d402184fe380401c9073019e41ec291801b1f2a011c0c5802100f21ee43de86a924f651840ca90690a2a147492a9076804309fc70080cf20f6148c00d8f95008e062c001802120ea034428e84c481a332fc0ca40cf84fe380400d8f950316033c841800520ee131c13f8e010036) (ReplayFast.packedGroup 6 0x175467c88f301e20e9c3a28747021e044410b8387028a514c1388059170a05642dc80a71786325c0768d51049631fc5798567080e02b202cc1db033a0162088c193032e2e12087c0a50b0a0ea42c0857b0ae6175467c88f30b0603c41d387490e8a1d1c2378475044a5a0408782472e625d541308269022205646158c9d0e9e326c1758698822302942bd85730baa07940ed81110fba1e544d24111814a15ec2b985d5080e04440f14261814a16141d485810af615cc2ea8cf92c91091e052857b075216142c085730baa33e407883a72c9209c2087c7450d12091c13d831103b6043c6154247992e064c62442258af615cc07883a707521d142c08387028a514c13886a503d62f8a10bcc2b033a2df2105d3351151078e052857b0ae617542c08c2b187a067c61b87250a663144086c51b13dd01663a283110d122ea2009c0a50b4e0f4420083d1013a0554b31801300b2176c0868379281e0f4411681bb065e02749aa89ef11e64954454819d03a32e0428e8b9c821b004c04e815526aa0f44b31809d0219071642e821482ab0274479809d0bb6016410b837900ba019c1204013814a0f442d38401014a016404e8013001601ac033822318c5004e05289d100b2004c27780fd02aa089438a80a50b8614da0aac0a50b86190c322853c821b090447940ff9b0206840c68dea80db55a40524059848e04340aa80ff048202941e885a703ae02dc105809d038a170c8de80ff02aa043459b805900da176c0dd8ea328a607440ce81e31c5d091e052810d0416170c0aa80ff00b201b42ed809d07a2169c8de81d7080217540e2809b016e03e49338ea3096a1c74284841513e6279c4f583b50935082e036809d02e2176c0aa80ff11e6082c04e88f300da05c42ed89ef01fe054468c8a2103ca0d74243420b87ca07446ef418b831659a46f5418b832e062c7954155813a176c03683788253079468c410d813a23ca07fc06d013a0f4407f810d02520a9cb31805f02a9074618a935882ab02742ed806d06f227bc02c88f3027a055437b81d103da07945188a491996288a0f6cf810a3a40920e8c35903ca2c341ae95e7153105561bc8283115207941ac413d94da0292094c0a507a2169c0eb80b7237a0164036809d045a107c66c83ef053e4884b98942e8243017ca3a410d814a01b407f809d0b4e170c0838031044614d468a937c820f02941e8956881ff029404e83d10b4e29d49a6405980da0164052810d0c8218dc3c785db013a0de439c4059814a04342f481d12c12140c2d3878f160e0274479806d00b202f431a8d8301fe041c0b840ff8a7203fa02cc0a5021a17a43c7959f2c1201b42ed809d07a208b402c83790112349432582cb2ffa1ce4130846480b3029439e9609013a01646b941198a3e3e8a036c0a5013a01b425596092e6d01b605283d10b4e01b420040bd88fe091a036c0a50bc20fac04e83d1037607b41a480a5197a029403681ed0232048409484f3013a169ca1a95a90bae23cc2bb89ef2a26142438f834f117e3c0c1408b0b009d01b605281ed023204840dd822d07d60f44430809d0e721cec3898ced0a0e0bfc1ab8343042a02f45eb88f32a9201b468a824080db04f40aa806c82430d84a83873a8233029404e820b1d4607b426a822d07d60c6411c88bf02325bd4391826509fe144c30584ed13de4d5403082a50c6651543cd9271024223ca0f1c9eb0cda27ca090c1e3009e120428d8ff3200237cc2ff812084cb02943918729117e13cc07e809d047232b44f78f0311e60fec140804f0a3640cc1328ff2850306740cf84bc84cb00b44474119814a22fc1f5809d07a208b42d381bb02320d2c39b83a30a0e14041ab85cd237a075c3d0858920be0a9208cc3eb10c20d0c08c94030756311403486fb0295082e0f6809d11e6082c120c3e50bbe067c2e44215997a0292105c0a5069e1c8c26a83eb013a08b40aa88b50a9a080a0aac5db289a27bc04e83d12cc602941a786f709aa0fac18c822d04ea010c278805900be0a9c152868f042a05541058f96842b061c4f389f30daa27d20aac3fb041605547dd8625041a17e4229420b833e0df42df876711b6279c10589f283db029426a83eb063202741e8822d0b4e06ec13a88f304ca090417983ab0f560ccc27983310ff227bc149872f0e56075c1ef804303da0fec09e9159042a017c4548ac304ba0a040c382ef1f523f2431282c885df188428d8fc5059300b45d5421587f6120c23f82770a3e2dfc32882c9042a37840ce8f82842b00b4302840b107e1aa444582150d7a3e9a164cdd9033a3dea0f6c22d04b607b41014293814a06ec04e83d104820bcc116833307d60eac19887f913de13cc3d58265237a23cc18c827507be60142eb80430e5a539426c829300be22a40c38fd30a363fa2149c48304ee0a4c10a87fb2492147c1648dd91bc200b4302840a8593147c156c19d1f250a4e1c0819d03163df213bc6210c5e105c0ce8e0e8483029413283eb013a169c2c0857b04ee090428442778e960e8c6928d271d4609dc1a985e305c21c54149844d048d0a4e227847e84cb02941f5809d07a2169c0dd826505e63a8c1d1857b08ae0d4a132c0a5014246f41f5822d052615ec13287252869099605281bb07a221843a582ad0af60e8c27f8b9b013a23cc18c82390b4e0d4c45f814b28a6))) (q (ReplayFast.packedGroup 6 0x2bb405243a78faa02921d1ce7f01490e761e980a4850f0a1c052423f847e0292055c0ab01490e0655a80a481a7034c052437d99f202921b0d52d01490d7660e80a486370c6c0524359adb202921a9c7ff01490d3694f80a486971fe405243498d46029208ec11d01490d0e5d080a4867729dc052433389aa0292197c99101490c5629780a486130c2405243118f7e0292187ca9701490bfe65680a485e74fdc05242efa9fe0292175d7ff01490b2ec0280a48563600405242a1abde029214dcd0b01490a4e9be80a4851f46540524281a97a029213fd5a9014909eea1a80a484e34b24052426ba4d60292134d37f0149099648280a484c34d1405242538ec20292124d2d70149091e2e180a4844b1684052421d8b8a029210dc793014908663c780a484171e2405241e78bae02920f1c5d50149075e2e980a483a31744052418f8b9e02920b1c5cd014905662d380a4824b169405240f18b460292076d03f06ca40d2074c3f3209902ee2918cc11c31029e05285c317421c8c0c74073a8ea1aba030cceb01490096ace80a4800b02942bd85730baa16141d4858119f201840028025284601cc3a287470b7501ce052839d0af615cc2ea874b074e1d243a39471053633341504061814a00942b980050802075c2bd83a90b0a16042ea8cf90e8a1d1c04e80b111e60184009955300e64e34b9880ba80e702942bd85730baa0ea42c285810b0633e42d88725014e11bc45f84cb08b101860528573000a10040eb80370b0a0ea42c0857b0baa33e404e88f3004a03c41d3874500c21cac39282c504d6514ca05807305b216c40ac8c9d009e2dbc64340739a4a3a8c3a385c680c302942b9857b2b95016693e9644804b02943a2839d0e921d2c2bd85730baa16141d4858119f2160c0028d830802075c01b80f1074e009402c806100e6027413588f328a63a8c692824080e715cc3a294230d1207ac64b8c1901d23432030c0a50e8a15ec2b985d5075216142c0800503ae33e4078874b074657bc18786ed0b6223cc34180a718de4dda02cc0a50af615cc2ea840103ae03c43a483a9073a0e8c16382c50162004c618830f0b620a3c021821b17361c746438c83009e31e464983211fc10096039931c800b009402c80a50af60ea42c285810ae617542c180ef0e8a0dbc0bc8cf90e961d241bb8d830e561c941ba8061034a079c076853313de078c345800501e216142bd85730b0232e461e82eb1ad10016362800518b503b60bc874b0e8e119c5bf924701da2e945cc81c716f903b60bc80ed0e660924b22889511324a3c9ca849d024a30bc9c98c5c824b007c1448079047201241638cd481db35242528d8a80c3029403083750af615cc2ea87250e560ea42c285810b061d243a58d8306ee03bc0bc8c3903565b6c052857b0ae617541d485850b02160c4f78cf90e961d143a380ed08ce2dfc227893d024a2e1464384a5193904963a382e30222510c5d68d891b2631ac6d285ff003e2072076c747017a22a401f8439022248845564061814a15ec2b985d50e4a1cac1d485850b02160c3a4874b1b0603bc0bc8cf901e211dc284850d13de119c0d2816315860744399801f0d8a318440e8d6c80b30294012857b075216142c085730baa160c67c80f1073a1d141d180592c661e54030846f08ea5a0428481a30e3a14d41a689ef0506079c158845c80c302943a4874b1b0615ec2b985d5073a0e8c0d881b3024a018438e89cf0dbe03b4034821880c302940d9812503621d243a58d830af615cc2ea879501e258cc2c087450e8e142439b842b12064accb1681e70d0a1d1c0bb811114fa01846bd40ed939e191436f4059814a00942bd83a90b0a16042b985d50b0633e4078874b0e920e741d18d8300b206c40d980fd01da01a47f587370416087442097cd043311041a5817684171d2407883a70e8a0524baa803704e2094a06fc1eb01bd03b60d981b101fa02f44e7803f061e052202cc0a50af60ea42c285810ae617542c187490e96360c0128cf908de11d402c80ed041627bc29a88bf0fba278a10bc4f505c5082e3a281e70fba199c0d1851d043231520f3c9851532331c54840ed814a15ec2b985d50f2a1d243a287470b021bd438e92210a6627bc55680ed03c7357c28d8d8c81db15ec2c0853313de05e41ce8747074603b445f81e31856071c64341e38e8e04464b481df04fd03b61a6828313c60ac413f4059814a15ec2b985d50f2a03c43a283a30b02079c18781a30e3a14d44f788a912d2077c22e4025814a15ec1d485850b0215cc2ea858301e20e8c02c802508de03b40f3830f00620444064853513de1e5438e820a822303c41d186ef061d043e0ed831081db02942bd83a90b0a16042b985d50b06009423a805901e20e8cb6e979d060a1424aab4025814a016416c857b0ae617544798111042e029c076859f030e0c145c08bb1004a1cbc5d24025814a2e24301857b075216142c0858319f2043c5c686252c8a225494781ef03e608e401280c516e9043e0528b890af60ea42c285810b06019c19d872525562ed429986bd08ce2b145cc40ed91e601640ce80a6815b1894b2240a7814a044410b82d90af60ea42c285810ae617542c18b850b720c1464e81590c06007c0f987f5251e211c44a8d43190e11cc2338c93114e322a02cc0a50b0a0ea42c0857b0ae6) (q (ReplayFast.packedGroup 6 0x36402c86af069a1a9a02cc2c104b62c72029c1e7096a068c11e80530ee2098416286ae80a7068c11e80272a0e11ec2208221077203bc02994bf1fea413410b918a80a7068c12381d70aea15cc11f84b503ce048c18382f704660eac1f3877307ae014c0fc85ef26a60a4401c910480a70ca416382cc804f091c0eb853f096a11ec12381d7024a08fc1f7828701de115c0138531230e44bc8698fd5063e04b45504027850e115c25a8027048e075c077851502f236b40d1805909ee014a02cc0591ebd014e015840b108a49ec0e040278c0a17f485540078042000c11f80ad096a0fbc11083b901de05e400880832bae5c2c019800710323db428881b8800f079c14382470a2a14cc24d8723000e111a010c0ad077203bc123805b00be01ec02e8539087a36c42b781e3004213b489d89ed09ea1c748b84021890233047e295232185000e05683b901de05e4001807d005e00c40d68021004e3d747ad881919823d7a013c26b0a2a009c0e69023065a3aa2013c0270a6226d48934027804e446c40c911e804f09ac0138819204a0b6c27b85d905c5009e1358167205100860778003006206b4017807d1b6200cc05683b90a2a05e401092470a62206402980cb019e009a0dcc4f7131d059e27b82e301a3176439c40cf96e21fcc93d84f70371009e13580cb019e09ac81b9153087e009c86240cf89624a9c06781df12d1033e2ca8ffe819701646608f6720ca3d2202ccf7320ca3d32029c26b0196014c7a08cc11e89014e02c805303863fc40e68ff681973a6c6608e9680b341ac0e3907080a7014c013909080a7330427b90ad064226da013c321130d008603e802f0062008473e8f3301c24804766402181de02b41dc807d005e00cc0188db100421a5c01384f713d9009e13590331ec63abc84590c303860b944b8898506420c4c38f9142804303bc018802f04d601f401980ad0a2a05e4067800709720cb42804007a2760dc47b48eb705ca13dc0c887d710d606e2001c0ad01de14540bc808308de11e400181a30042001c89d90411ed213dc01581c110d649243eb840b0c0a08342fe909729ca45b416c8c6703223ada003c1790a2a03bc05681a30042058404181bd004e3d8c0ca886b251e4bb48458515032a21a44578d41048e014c29991430c4201642ee85f101a217cc3808329040644f4190932707960be463382012186001c14a83b080a7065443888252066226c861862500b217c406885f3040644f416c871d24ba0d8c1559102804f05e428a81a302ce020c2fb81cd032a21bc44c95251e96592c30e80588043446c89381cd1eb9000e056808308f211bc077851502f206b40109507041a032c029911b224e3edc89484f5037221ac43492490e06102c01380031d564e3c9968f088197032c041420d81a244ec300917081a317dc2fa914080a7145402990cd21a23e9486184f5032a21ac43492490e06102c01380031d3a4e3c9968efc80a7083489d8fcf22e2014c18f84f5032a034443580032492102a106c62500b10086041811708de14e423c80ef0a2a05e4269853d224e3f3c01080cb21990086029831f00424b1c106862b04ea1dc48b7453d822e11bc29c80ad01de05e4065853d22364304016862517561c74894453d8bf214e428a871d00b20654312886b218643449478e0889a711bc23c80ef0a2a05e484b90871f3214d483680cb819641621dcc247044a09a4273867f0d9610ac2698082815b091c05682690cfe0232056c035015a1864175839c815b155c01a80ef015a421c1dc8db10022020c69e805d1f32548c83643b9815a11d404340ad8aae03bc05683b908ea44921dcc55701de409401a95bb1e12449405180e11d5502b60ee8557006a02b41dc8db10022020c69e805d1f9e548c86643b9815a0774123855701de01ec1a483b91342068c18991710a7a3da2056c1dd048e155c01a80ef0a2a05e42fc855b25aa32540d68475032a0a1c43780d7113202b42a6455b8aae00d40d1843d050e11d404680a31b6256ec02e855b2a463a7477e80e12001156e7c28ed501c23a0a2a6d0cd1e9641b49769291032914f6172909280b301640ca4535a8c2008601081948a5f26d409f88aa8a070ecc8db44ed8e4614e226ac4d509da451a008c00d0022020a280c50106ca33047b445019eca0fcc7b144f187e64552276c36522c113561f98cc12271132e27b82e28833089420c82c3001a35e225ec0f1037e481225bc4e7085512d63318261069a00e42b044ab848e4b2a24dd11d06ca4492240ccc1223504fe30482e10e69029609f80a48237046c05244778b3a0292232d4970149117e2c180a488af156c052445388ee029208bc1170149114622880a482bf057c05243b9877202920d4c1a90149113622f80a485ab0b540524445a70e029211ec23d014910f663180a4803b0074052441988320292217c42f014910aea2780a4883f12dc052440189da0292117c22f0149091612280a4879f0f3c05240f581ea02920b9c1730149047e08f80a487430e840524303860602920b6c16d014906d60da80a487ff493405243efa87602921f5c821014908a611480a487c31afc05242db85b602921c2c38501490d9e1b380a484430884052417b82f6029218ec31d01490e0e1c180a487bf475c05243d395ae029211ac23501490ed6aba80a48753) (ReplayFast.packedGroup 6 0x85e317809f0a2a091c2c485291fb60cac13e87fd270221cc64c82971ee24e748ce421383fe00340fd8201013e5054943800b2f46107c250826883ff07ec8a8863729de3f1ca0a8515275e431c00680f10402027c0bd94310012193c0ee823a82f7091c1eb848b0d56584a006c1fb0402027c00684d9229100363e7824703fe0d9c006800b0896129c2f18431259605ea100cd871a9a182c9ff40a783f638f472d860b0c6e029c5428434814f182c5d4809f282a4a1c0058437083e128405341fb813e148c71e8ba91caa07ec72f939d1ba6084c07884a1041a4ebc0048e110402145412385890a5220346f242138c2a246c21a800d00161f3c25384aa83f739545d4809f03f60024107c52d041a1904a9d81ff0896002c1b3420d81e212842c741fb9caa2ea404f86bd03f603c425093af1c22080428a82470b1214a40ee8de4840327bc8bc851f1bc907ee5d4809f2526381c3dd84f303f6374c3e7824703ff15a495e41f99cb211548b541dd8d7a12320e5c19f20c506f60de8455042506f670d83f31c3d069e1f98c8882db148426e414396aa4bda09ac0bb21da12cc70f412d92d2077c4f340ed89b6148c2599036819f148c2a2408381060ad4943408381061f3c0a584e7048e089416185890a9210d478d800b0831020e7768431051610cc2f18a8505a1011e13487cf05b9004606784d901e2017431c86330c6a17a42f185eb06360b14163809d008e0b6c0f189ef0aee03b44548011098205b40fc81a50e5a0faa008c01101de4734041833d188903b608883ad22fd011e02e82c7013a0b1431986350636033c26c8729008e27bc18a805302da1644260811105c613d42ae40478e5e1ca431986350636033c26c805d008e18e42f1861d0c8e0eb4163809d058a09d415380ed027616cc4f340ed82f20ce48009025208e0c841fc820f03361ff409a926f25aa0d7c09b82e704063fca067c12d00ba18cc31a81e706361ca43978635050e01844f784210c66033c0768111093d03b614388a901da059c286813703460afc82990271bea40fc0a1808682cf5e8c0ee803f0365033e2f1822501e210c449e80cf01d904b6096821903cd04b602e84d9074e0b1a02ec05d06ee176431a82db008e18e43199201037254141c589ef025a020e02d8461010504b61f184e480bb09841bb85d90c6a0b6c02e832f008e18e431985e909b2059c0968cb307ce36aca61412d8bb20b041c5812d13dd059e07881b3036208a44f784c30da606e41c5812d93ea1be44f2405d82ce0982023c12d008e069c02e81678bb20ddc0e581f880bb069c31a804f008e18cc18d805d025a0b1c04e8167039606f20fcc259039b4e740d941cb806a03bc96a939d19b9059e0d382c7013a0b1411680470c6618d418d805d025a18e40c781630e5e052c0b384a1039600d40ee849725aa0a941cd85048397013c0dec1111cc9069e31a804f025a011ca8981a7058e085499a41a78bb20b6c099416d845a544c31c863309325e8c8d5800d0016099ca874047825a136431a805d008e0224319816d0636014c21081a70bb2044402741a78c6a0174023808900a6108431980ef02da0c6c31c9201009e04440d381b985821d441f39206834f54142444047808e393a0b6c57d22b9059e68182b702cd017631a812d08aa12cc8a1951300ba3aea0b3c1e30e5e07c2096c63522d211541b28e57229a0774a62831513de016c274405d81d6013a029c0030876091c07883490066139c3658445062a052c0964033824617640598033000610ec091959b035a042c02985390e46111c21e81b500c60e0437b84d905c604ec348921511ae228c02e866307e61ad202ed21511a61f94ae2809b00ba291c2cb81cb12e5017615d83f3243500ce1c0812300a6000c21d816700ba00cc25a823f08b60fbc013403382ce048c02e82e300a6137c0918167048e13640b680630276016c6d881a70cc657142a88032834f5644b588a308067048c12384d902da063c0d3816100b6000c21d97430702106c00891cd002e134401984cd058e06e4388871d0cf2186c261848b120506e6031824710ca1cdc33186cd0d6e22848e7966f148e5644534416d834612fa0b3c16100b6068c110826b01721362091c00703cd0176001843b00a6111c0d1872908e1014e0778123051603c412382930942052c3b180a3006a478c21b957f03ba000c029812d035a004400b975100ba018c910816701665b6a0b3d1ab05425ef4a8182a5058a05b4bbb901b07e60444888412d848e34f429584bc80a700d402941238516032e0788247015b17640f1405383ba478c39b4021a00e40143569008800f0a0407884d8800702b40108003000e014c660824703ae049411f84b507de088428a81790196098409181a3004e07347b74123848e075c13081e7024a08fc25a83ef04420ee411e871d019f009c8c982e2819703bc813864708f6110412381d70a2a05e40e68f3503463e1c29a90030a4a592a029c021000602b481a824703ae049411f84b507de08841309149004f0f6422e40078042000c0568007228e206412380210006079c143854e800f091c0108003015a079c143800703fe009c23d844100fa091c0eb81250aea15cc11f84b5077203bc02981ad1a7a14c4065826100721cdc30b94e524e60ca48e48c4726a60a4488240cb847e)))) (q (q (ReplayFast.packedGroup 6 0x4402c84d900a627bc0c78163029602fc06d81c9034e12842c4841d2b71036e26c80530842032e003812c817f1084003812d088d0166008817900b21c8c02384d480b306d427489ee8023001c008844d03ce0164237812d011b01744f74059802227bc9cd805900bb412c28e8f9280b3001c226812c8023000c140843b17d1001e0038260801303c40eb400784e2001c008842101de032c004829b19ca086c1e4840d07ce12243a8967701b21a9c1f1896913d602a473c400984e2001c008842113de0174128847508de11e404683c5058209d40f586a5018a1a2475c851d00b2146c743889b001102362ec801100ba11e4237847504a2001c4f780cb04e203bc3a882bd01b202340d1848907c61a9c0b0851d1db1023600880ef04e21d4415e80d906d6001c21081ad035233d4b8b808d017e392438740bf82f2059476481c71dcd023606c86a7091202340b28f111d9e0764785408d8d4e0384763405d80ba136406580bf2442001c008939b2402023406d84890bb207ec8bf40db8022017407786150bb21cea046c0cb2442001c008939b00ba09c421080ef057a466c06d8035085a46ac30a808d02624e84b6d833d294902fe0958007002201749cd84210366480406d84d1005e5aec079863b07c60f9c05f82a48367004413880352742017406580ef240206cc15e80f30c7617640dc41b380224804003939b07c605841f981658d4e122478f41618d4e122478a412b80ba13640788011000e032c07792010bb241e40f18d2b025615dc3b586cb05a6161c02d81a30fee10ac139936a82570e641c881e881e7004407780d080bb09c400880ef000e0c9411d805d2c8d036e268844701c212ea065c271000e004421080ef04920cbc129822f2cb64eec634841301e20f1426c80c50d1211d4160827503d601663528ec11d723acc74f8e991ac900461bb85d900b2004400381cc8133273c39d405986ee070a019c0d90d4e0f746dc4011806617641bb8271027e06cc0d880f50022193a019c03308da0982019c637000e5f4409540078066176400382608067047c019837703d900ce1d180cb00a6000c21d80ef01b617642e5873b050226842b7843d034600cc062868903d61a947598ec11d5a07647404033819600cc03e80ef000610ec2ec82810ade10f40b08d3b0746068c0b2873b04e2162c36682a7045201bc1e28ff5264e07a406c8099072e016404d830d13c60f8c4f980f3077655843e44033819600cc06dc0030876091c11284e704fe036c22281a326c500ce01980cb86ee032a030c46700c1032e06581b10366098407a84d883db098426c81e1038706cc07a81b083133cb480b81d9202102be057822506ea300c90191e508ea075a08bd01307e6405a067c0cf1bee115482040afa40604dc1ba81308047008c0e181910f8e02ba02ac3e5047e09640bc811726e600c410b80550a2a07b468a821280ab3e04813847908de40a481280550c46062210bc1171f020f9411f82590a86409c23c847508de40a4811902500aa188c204885111324baa08bc117042e09a62a189ee84cf0fa40a2421782aa27b208bc18707ca08fc0aa82591f7211bc08b853908ea3ed44f684f50e3a085a0c4c409109e49ec0c442139f0207b428f881917a6099a0aac269030e3ee41f2823f04b209f40b18269030e11e47dd84751f6a064c793803105de061c0bc82131a3a05547d693a7116a3e849368ed282ab0b14163815500fd09f613481871f8509a61f2823f04b2409c23781ed088a27ba133c7ad009d097e4f7825b8a8627b212cc17907ca022411fd811090d08ee30482e10bb21cd2002c3950009020e08a808305a108ce07881e2845b000c0444119a64a0462110c849051d085e0c38fbe84274cd47c04201831248dc20541ffa1125b2a0e6c7390e7654ec0e680bc83f70d942784131836600d496a40e984421082023c035008e04c4078829313de11dc81f80e90a3611940274131808e00d414584350bc609a41a889ef050e10bc40f9328808f00d40f382870bb208640fd88f3051610bc47594070262011c013854a83f7079c2ec80f1052623cc210812c8187040c061826a831b0a349ab416793ce0794479415b848e1592091c5d9081d040612381d081cb0b1c1a082c4801b039422a800d013e458a072ce55013f00342ac809f001a154a04fc00d0202027c391845522f5027e080800d013e11546b1816702464e74a8c80e502c61cd2091c101001a0024091831513de0fec0ad872f0e5a0c220b3c10108aa00340048123062a27bc1fd909902ce11546b1809f01ca058c8bd416789e63dac0b3839f22ed059e396815b836623ca091c45523565e8c84c803f024645dc394917a82473dac2af839e820300342ac81010e5e398a080ce2f226223cc00685530ab204042508ba91c96027c0b3841f0989040615b81f081cb16ac15b40a7807e04048f497b4801b029c00684150aa9029e00680a709663952053c0a70c6e1c8c004800d082a1cbc2cd84d9282a53bc0bd814b013e107c24983810e520c5c2c6818f250e010c1238515275e0e940ad80e51bca3844195862f082a381c30281231cbe0a5c27a88b12492108a091c09f0e5a097c2cd82d9031a5102053c1232829003600681fb0402029c0ff8213275e435c078809f230e12841068009042e45e44f7851f1fb5) (q (ReplayFast.packedGroup 6 0x104026861925520dd4a4e83cb04ca04dc19d8bff09d6560c09e81ae806700743238027022a00d4006802302f2491c035864504de305c18c801b003e438412184b122162e6c7a94027804e0074011802908ce011c01a8179217e118c87a4027803a008c0148467008e00d400681790432009c31e893d00961ab487884632179009e0118007004e10842278069025a0382013c00502c6082c10c818f003a008c0148467008e00d4006844300920dd43928453004e198c3449731018e08e404e9117007a162403284a9053e00ca01ec01d0afe14a40d586e1003200f400d85f903e9009e01480230886058c1058219031e191c00e8467008e00d400681792f1a012c0288529004e0382024c00502c6082c10c818f003a05e432381b10f8614a4024978d00960146013901b2c4e2dfa025d0ef08c642ea024c6632562095c0638588806b008c00e8035008f491c035864524aa305ca144035803a00d410c8e26806b007470586250052008c00680351c32012471080470c26183c00d82c91c45012600e80271bd9011e00e8e0b0c4a05e4011800d005200d470c81c71b9a17dc32386890472011c00d814f02ad011e60095070f8500d62338e1c8053003400e84d90b69003600e8035005216d42578227003a00a401a85b5095a00340118235095e191c0238b911b76083402480a11046534a024c007003609b41258a6f14f602cc2a383452c5d011e2918029823e0074011802906ea09440748007025a3e7492a837505b200740bc900f1bda3ff48dd804e8053007401a84270852191c1288a19004600a40248219008e491c0358645079e2f5422780f107aa1c5417d404784a203a450c8049043201cc55b80470e6e0d3c37a80690bd6113a023c25101d2011a024c25101d2286407887390202011e7f58b0f24b100a600e8035004605e41ba836f248e028400d85f90052389c85f8523003e00ee31280490a16591201ac6470176094408a40298e561c94011836f248e00743238029026a148c2da8b8f1c4a388c70584a102c6117c0158ddd0a5245e2015c51f03b900a61b7837504a2286408f80e9076e01ca011c023003a191c0de82d104a202f40038029031e086401583752b361cac05081a50036278c1038085025900ae1688005048e094405e81f10362273c01f87371a7a14ac0df85890126025424789030c32184413680de8053008c28a801d0c8e06f405e817900520dd4050801b0bf2065443788992c8a188c8814029803a191c0de82d104a20262011c01d0c8e0b4405e8023014202bc17540238036108400e8647037a02f41688179004608e40148e1b003e0a243fa939500f201c40228ea100763c02014c5f913de007432381bd02f214740158ddd006a07bc14480291b9a06940b998131c2d00d6311814e8057007c02585b70511008e210801b003a191c0de82d104a205e406286a51b761b14750401d82c2008c09880350312016400e80ef02ca11bc03e807b02f2016c02389ef192a01448768f5509ee0704015886a80a3001c4f7824702f2188c0ca886900c64bec204805700a2022c0ec90b71dfe035c91d932d0ade0204878408b848e001c7a38ecb01ae48ec996856f1eb202060e9811080b743e47a881d921d100ae01592490fae102c2f886050bfa41ec887820318ce0b640c88ea4808f02040b08023026200d40658188806b03bc0988161004605e40ae4023803a11d480a80e901950076098817700a627bc023939b080604c4029939b083612842578bbd006a10844f780f101de05841fc83f31a02437c7a88cff21f63a8402c805b022e0b5c881816306fa041400b808b003a008c27e948e804703bc0988736803b0fb421680af003a18ec87e401d99fe34040788493068e43fc17493070046007433789ae808f03bc098816102f2011c0b2417781de04c40b0817709b244140b283f3006a10d487b85e306a105de09881610006114421d841a8263058409889ef00a6340c25b81e1000e03a48758f5309964052098c16101de05dc09881770a2a0c940d190e90a3643cc3918598834705dc1fc8515064a02040b0800706ca404c171831d0e52143a0bbc515064a11e487b851b03ce1c8c8864165a1d6441487081d91ea505860d1805882bb437487181c71e9d04ee4f189e512d20fdc41a87e518ea5b944f5842513d901ce09d81ab2db604ac1688073022904ee10582d1022a04ec00a813d096a0b341ce413d80d205da09dc2d100d2045469e80739b7a502c03940e181c2016410583a900c604f40d881ab1f2627bc1ba851f00ba5b6c92c804e825701640d8824701e70a1c61c40e180b206c405fc00706aa0dbc4f38c1b2e5220cc8e5956313e9016600380bf00a61084096805900f6038405f805324b227bc1289328817f03840798011043201bc00380bf0842267c15d89eb0a0625a205fc01104160864003871513ce306c05f89eb02ba0cd205fc007017d03ce00380bf0259038602c823d01de001c4f7842101b611bc92a80e1025a27940278f870646409a02cc0590876000c9cd40e181de0d3a013c007004e02fe150808480b3016426c80530842001c4f78011041603bc05f86470e521c8c12e88a9050604ec07080f3015e0fe417140f3850a288c1738ac281c30fd42d940bf80b213640298421000e27bc05f80db825a22a205fc0ef035a) (ReplayFast.packedGroup 6 0x91c0b88015007e058c02388f2809b091c2bb842b02ea11d40a14015809a00540b388f303ce014402b8729005e0b4202bc2470aee0fac69186b080a3091c2b685771a7e0822026c015048e2d54064816702e223cc028802f848e125200ac247092a059c00a804d048e05c45aa8057005e073c1239055237a0b1cbcc402f82c6094401797d70e620cfc39d405782ce0054026824716aa23cc2b6847d02c609448f9805302063a8c69f804680a7091c6e7404d848e2d540a184c12f46033a00ac2470266091c2bb804d1a465aa400a4051807e05d2026c24702e2059c479803f0d62058c023c247033100fe19f824713de013c28d824713de40fc0b18b0a806b061c00d4015848e15b45aa8d23262e0054061403384fe0114046402f88e63bb2014c9ef0066098c0a88c1b0db228e200cc7250906147c7c34011809a00a40088019005e1ec401f89ee805f0134771856d0052002423d87ad06ae04841e78045006200bc2ec81d306f24cd490883e31dd50066004804d00520b644f7803f079e11ac02f80450f5a0d5cbab88bb288e1cac00c8035010d00fe27487251de9004602688f3005227bc008836913ca05440238de28023045447983bf007e09840b380510022312c1638013058901460a083870f3e5e2a026c36f01de0dd4004811501d2001c096800713ce127409d40298012057c014403589f607fc2fc928f112a5914310862521a900a6014812b03cd00a612380f30006039c72c4011af02004cbb8400980220024014803505a100a601a84d90052176400380f1050204ca024c0b3025900a60048011005202cc09680ce805313640048011017a033c00293350082091c0994009801204cc0048007084208d409680be801300440148725001201341b78375248e063c0a585d9087608b412384d907b602cc09680ed095e12843b1804903561c640a4404d8052002439285d9087608b4008804d02ce03b2026c4d9275e063c2ec843b045a12bc25088f3009a012603493c10091013612385370696029c1274049848e01a4294845f07362e1c07280dc8013091c0048011087608b40414029887608b412380110466136404140118e4e1cbc00880ef009a5054289802900910136393872f00220b6c4f7804d089a001c06d404d8e4e1cbc0088007089a0b6c077836f0e5a0694184812d08c25e8c26040118e5e1c9c044801102b627bca0a8051059d0046393872f02360d64044872d02360044a7785932f4600fc026805180ee23ca026ce691cce375427c819a80930e14123895f0705011e0ce8f86808b004423781e680173f8c005402b800600ac0bf81851e7900ae08990308023002c00880890017002c0fc85410056463c2918e5880575054123834303a203c4776400b808a002c01584c70a4611548ba402b805605b40a5820e80572edc2918d8e801701140b68003008e147c4f782470a724eb417584990146027c01591e300164ebc9e0804905fa3972024c523215e3b0c86c85ff04961972015c0470a3e00aa023ce6b0a46468a015d3af0056148c86c81dd234100ae734802b1c290116022843b0006147402489ee808b011402480468097001c4794049936a14e2022c04500164a22022c0292f460114222804793de284c1c64045a80e5e8c250951302964f54a0a8bef083d00a626c859301e20a04a0a400398e631c47ec801b04a2000c7ef80291fa618dc9448819282a002c6f5824702f64a8425997a31f9500a67ec801b04a200a422a8dea80533f6400d82510052014c26240299fb200a400d40039fb2006c1288cc107e6148c7e58fd31bd62f4c00187b080373f640238fdf009601146f5847508de3f2c7e9862300923e7c016801b17563f9a00dcfd9009601146f584751f9601247cf802d008e3f7c2378fd30bee006c79584f703b23f0c100851b0e423fa200dc0491f3e012c7ec80451bd611bc7e984751f96011c7ef803102c223cc01686230bee4bac899889505b2492400d8269081501260228deb009a3f9c9688fc300920144479404d809223cc0268f2b03263e4a028c19f1f25013602380491fb2012c0228deb0d9a11bcb6e804d077a0c0439d404d9fb201146f5804b08ea1b3416540499fb2012c0228deb08ea3f2c0238fdf02f20584024404580de0dfc0238fdf00de01147e9804d1f3e0ab4362404d808e3f7c0378045017a2e6c7f38fd3114e011c7ef8fd900de011405e82eb09e6012c44b927b055a05a2025c4d91fb1011e7ec81e11fb213646f582ad1fb211b47e980471fce1c7c7f485390219011e7ec8473094a3f2a022cdeb1f260dfc02280eb1d1101160f3804d1f560f3c92a8deb0a460944233804b1f963fa402280471f25011629380371bd631c46398179089a5c5c060933301263b74a188045044a0a640a98ef11fcd01366f585231bd6119c7e58463055a37aa025c46d1fbe119c7e5846f1bd61bdc0258fab055a118a025d255079e36b40f14049838e3caa023c46f11e606746f5400f801e00bc1814041837612bc147826b079a1074154403b8d1e4cd4124803b0d2200f60ed898080771a44484403581de0222019cd19148500a61288088804f03c40564023858e101c0f1401f87860dcc1c4401d8d060ed4343401b844610f2006c64702f20074011800d005200d40138115006600f400d85f9003e00ec85c403d8142))) (q (ReplayFast.packedGroup 6 0x1c05940118d2219b442a80e32b1e0dec8f5400b8cda21644518add07e1000e00085d904f600042ec835d00060db41b9800700120f84479800b028a05c400d818b04c211bc4f7805d02a2076c4b8400b8002001c2ec835d00060dcc00a814500120f844798011003a0d4ca8286890015007600080070bb20d740018373002a07f2008c3e300020364001800900c61a9c00385d906ba0dcc00a814507c223cc1b680112cba0bc400e817d049a02a46db81971cd900766e381971d9d004600080030012018c35380070bb20d741b98015028a0f84479802702fa0934054801f2c920044001801d05a9009e76c81811d9d007e73781811cd9007600080030012001c2ec835d06e600540a288f308de093a00ac001000600242ec83d3002a4eb4222872108ce0bfa00ac00109ce17641e9822500060dcc004835d000e03d445684b70e420182001c0010bb209ec001400b9e7a043c7bb400380021764005804b06ba001c00180f50039000e02581750006001cb2e8014803b262ca2380fe8017002c26c8260801700040134003800e23cc00085d900061c54068813f06ba001c005801f0112193c31b8315028a1dd2005c0030bb21c54068800b01ea00741c2840110321dd200ec5d900061c54068846d05b5002e29c838308da14ba001c0010bb2012c0058003003a0004005804b0bb20d7400380c514fa32cc10f88bb070e060a00ec5d92bba0004005804b0bb20d7400e802b0d121a940f585a8805700042ec835d000e5d34133401d8016005602585d90055002e0038495009605d4000800716aa17641ae82a3014a0322001c3e10015000600e8015000209842ec8003005e012c003856d0aee051c17983a108220d841598009005a3b8c23a8d2503ee1c84284401d802a0074000804b03b61764001803101b202d479140318002012c00e801503b6176400183e72a0a25ac15c803103964464202913680630004025801d043a00f400a81db0bb200bca9e95af081a25c44b7835504a9005600e8001000e087424483e700760054000400380020c441f38003002b051c1e3812280070c440008007048e087401880150bb2000ca34953d1a560db41ef838f05460632001c0010bb2091c025801d03b600bc003803302e225c40a88002806700042ec8007048e54f4695836d05461b8a018c0010096064c00e401580020074123804b043a076c188801502c654144b5803328d21c4c2679271006100ce00a801d0002012c0ed831102c654144b5821d007a00bc7bc86f912e2133c1b682ed006325fc3378f76805f091c4f7401d848e00744f7402d848e11bc9cd401d8002012c1fd801502c60004025801d005a00bc1f2815500662a4a017c0010096001c07a804c805b000412d804a803b00540b182470002001c1b68171003a11bc02e401d8002001c1238171002a058c097804a802b0984000c2470002108410e801512e6260400c812d2c5d00661d78b0907d225ba00ac9e70576077c1d991c3043a27d2008c3bf11e50006123856d0aee00540008019005a002400880691e060e4c9aa844f10261434b5485e30bd2119c395801d05bd004600a8001003200b4017800911e600441288163006a04ba008c00914320042017c2470ada15dc5e9802f0a121cac022402d8032000400a82470ada15dc016939b17a611bc3658356805b0064000801511e6091c2b1802d0e76058c0ea402d8306141c08a816301fd0066000801511e6091c2b685770c6e2064a0a8469089e1424034872d0481000600a88f3048e00640239335000200b45aa8031007d000600c8001008e0054479824700a205d41e0898b089e4964325873680a300640239335002a23cc12389ef043a34fc01f898b28ea138a023c01511e6091c0698139024e3c0c01682410012011c0b182510b6204ba023c3cd051e091c00a80d3024e3c0c4798139005a09040f3872f002246f405c8167058e023a016c05f00fd000600c83e9002a0f3c479824713de087400080d3024e0c147818241273620645e9846f00be1eb4346834f05ea04a4014400180320054479824713de4cd40008b551a7e032424a817480030004127830501f1000616c83cf048e4e6c40c8bd308de1eb443c81e7009e1874395841726e6084c18580870bf2591444a8893251e1aa40f98001005a046200cc01511e6091c00c8047266a0514028824f26e64e6c237872b03cd01460239335003200541e7824702e241540348feb072645e422785eb0bc6192c37a821903ce0c3c39c846f02de0cdc0728db8808f0064479856d008e040c0e9805102ea093c004872b061e014a028c01500be003c03f4047803200541e788f3048e0874693973926aa113ca3a844901aa17ac2f186f50432567cb12922b03ce2de4237829f055d006600a88f3048e27bc02382b100a2349c9aa844f24b211242f185e90c961cdc3988d2f02c600445fb853b02ce0062028c01511e6091c2b68577020601b40e9838f00a2093c084939b10322f4c237805f01721eb4008873680a30054123905522f2014c1288495058e059cbcc4047802a0f3c4798247266a051401f817120aa01a47f5839322f2113c24a864b02ea1cc419b816301ca5e6201fc2470af2093c9b9939b10322f4c237805f002222ec1ff4015802a059c12389ef265200540b3824713de058c02e401582ce) (q (ReplayFast.packedGroup 5 0x1cac392804f002a110c61c84ef038a004a00ac9ef0052495420b8dd71f1e3e0c13b807517550036000800b001e05640f1800d0e4a566c22c400d801600140078007001223cc0ac8025003e000c008800d06b60152006ca3b1466003451c4011948e29240068a3e800b00040078007001223cc0ac81e3004a001400880190d4e0054a1b89ef11521c9414e401580020564012800503ae002426c800711e6003c00880190d4e11bc1574011803e000c009400f800e00440078f9a8023002400f80030022004e3449781058e16b2008c011000e002447981590376001400183d1042a041c05b80fd038a0054009817100325dc41628016803306ec00e4013800205640dd8007001200441e88215020e02dc07e81c5002a02c447981d709b2078c002800302d65d0c009847f09ae191c6c193f10072005c5bc935313ca279c34794d1235d005e80781a11bd9004e000810701fa07140b58215016202dc1e8815903ae136401281bb0006088423987370a56162411884910bca10e468e80130121005600080670086042c04d814d11e6078c012800500060d543978725017a013c00a816b062a14cc21c940b09c2488401c89e513ce15c48d787b3106620dc1f180210f9609d4108832701ee1fec07d8075019a1e7200ac00102e234fc19b83311a4e13fc04b401180d2004408380fd03890046000806902b2075c00484d908ce078c003800500221cac00a801726aa373c13540178002001c0dd815905fe14a45918018802b00040ac81d709b2009400381bb000a000c5aa97591a9e110429485890046006c13c40118002007c004868900d23fac0ac81d709b211b400388f3004a06ec00281750e6e03f49aa84410a52162493c801b002200dc06f4011800205640eb8007002e128c11b86df00310026000815903ae001c0028349008223cc004801101da53bc2604011800e003c97b400980ee00240039373004e0224549400d8d22170424280110e85002e015802d003e000c070800b13ea00941a6820b00c60ccc078858b09b232a44f780ab20b600e400682c5048a04747f593e120963bdc28c85170006117400a84c9036e1f442b588350fda0ff463a8dfc80172604016801f000600941a6820b00c603c42c584d9194a32a44f780ab20b600e400685bd058a091408e8feb0d1e4f848258ef70992145c4148977001625fa016c01f005623cc016802f0752018c12f402f94d226046638a58805b00ac078802513e900ae01580152c5d00ae00189e6804f01dc6f7881f04b1007e00081250432078a00ed1f10025006e32d86a0803305648f9401587660062007c22b001d00160028c8e800f) (ReplayFast.packedGroup 2 0x80030092007c00188f3266a00140f28159237a291c01289fd14920ae41024005803e000c479933503ca05640128010800300040058159000e075c00484d911e6003c006846f01f20004003800911e6003c0ac81d709b211bc233846d000a078c012801f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40922 : (runProg 6 (evenMask 217) (s40922,get4 s40922 0) p40922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h20 h39 h44 h56 h64 h72 h79 h80 h84 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4189 u15 15) u20 20) u79 79) u84 84)
  have u81 := (R (R (R (R Z4190 u15 15) u20 20) u79 79) u84 84)
  have u33 := (R (R (R (R Z4191 u15 15) u20 20) u79 79) u84 84)
  have u97 := (R (R (R (R Z4192 u15 15) u20 20) u79 79) u84 84)
  have u8 := (R (R (R (R (R Z4768 u15 15) u20 20) u72 72) u79 79) u84 84)
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have good : Claims4 f s40922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R Z7414 u80 80),(R u1 Z3 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5213 u15 15) u79 79),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1632 u64 64),Z6120,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u49 Z2530 49),Z6794,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3759,Z7509,(R Z189 u72 72)⟩,⟨Z1171,(R (R Z5330 u20 20) u84 84),Z1171,Z1171⟩,⟨(R Z1869 u108 108),(R Z6306 u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2780,Z6912,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4930 u15 15) u79 79),Z7658,(R u65 Z441 65)⟩,⟨Z1347,Z5530,Z1347,Z1347⟩,⟨Z2172,Z6460,Z2172,Z2172⟩,⟨(R Z3023 u60 60),Z7109,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z5072 u15 15) u79 79),Z7794,(R u44 Z569 44)⟩,⟨(R u29 Z1473 29),Z5968,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),(R (R Z6626 u40 40) u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,(R Z7296 u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,(R (R Z7433 u64 64) u80 80),(R u1 Z39 1)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5235 u15 15) u79 79),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1736 u33 33),Z6164,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2577 49),Z6824,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z257,Z3827,(R Z7541 u40 40),Z257⟩,⟨Z1198,(R (R Z5354 u20 20) u84 84),Z1198,Z1198⟩,⟨Z1951,(R Z6342 u80 80),Z1951,Z1951⟩,⟨(R (R Z2834 u103 103) u120 120),Z6973,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z486,(R (R Z4951 u20 20) u84 84),Z7692,Z486⟩,⟨Z1369,Z5618,Z1369,Z1369⟩,⟨Z2203,Z6500,Z2203,Z2203⟩,⟨(R u124 Z3082 124),Z7165,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u44 Z585 44),Z5113,(R Z7841 u64 64),(R u44 Z585 44)⟩,⟨(R u93 Z1494 93),(R Z6000 u40 40),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z6692,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3323,Z7321,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R Z7455 u80 80),(R u65 Z71 65)⟩,⟨Z1102,(R (R Z5261 u15 15) u79 79),Z1102,Z1102⟩,⟨Z1799,(R Z6204 u40 40),Z1799,Z1799⟩,⟨(R u113 Z2615 113),Z6845,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3873,Z7579,(R Z295 u72 72)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z5402 u20 20) u84 84),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1974,Z6378,Z1974,Z1974⟩,⟨(R u113 Z2921 113),Z7022,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z506,Z5000,Z7738,Z506⟩,⟨Z1400,Z5691,Z1400,Z1400⟩,⟨(R u44 Z2244 44),Z6536,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7205,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z671,Z5142,Z671,Z671⟩,⟨(R u29 Z1510 29),(R Z6042 u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6727,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3359,Z7351,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3682,(R Z7484 u80 80),(R u65 Z125 65)⟩,⟨Z1137,(R (R Z5297 u15 15) u79 79),Z1137,Z1137⟩,⟨(R u44 Z1833 44),Z6260,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2731,Z6876,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z355 8),Z4906,(R Z7635 u40 40),(R u8 Z355 8)⟩,⟨Z1315,Z5454,Z1315,Z1315⟩,⟨Z2083,(R Z6420 u40 40),Z2083,Z2083⟩,⟨(R u124 Z2976 124),(R Z7069 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z542,Z5041,(R Z7770 u40 40),Z542⟩,⟨(R (R Z1438 u20 20) u60 60),Z5768,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2299 45),Z6582,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3208,(R Z7247 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u8 Z792 8),(R (R (R (R Z5194 u15 15) u20 20) u79 79) u84 84),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u29 Z1566 29),Z6082,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6769,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3430,Z7390,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3531,(R Z7419 u80 80),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z953,(R (R Z5220 u15 15) u79 79),Z953,Z953⟩,⟨(R Z1653 u80 80),Z6130,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2550 113),(R Z6805 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3764,(R Z7514 u40 40),(R (R Z193 u72 72) u84 84)⟩,⟨Z1179,(R (R Z5339 u20 20) u84 84),Z1179,Z1179⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z6314 u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R Z2784 u120 120),(R Z6931 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z455,(R (R Z4936 u15 15) u79 79),(R Z7663 u40 40),Z455⟩,⟨Z1351,Z5586,Z1351,Z1351⟩,⟨(R Z2183 u108 108),Z6472,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3029 124),Z7119,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z573,(R (R Z5077 u20 20) u84 84),(R Z7804 u40 40),Z573⟩,⟨(R u29 Z1477 29),Z5976,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),Z6660,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3296 124),(R Z7301 u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R Z7438 u80 80),(R u1 Z43 1)⟩,⟨Z1042,(R (R Z5240 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1751,(R Z6174 u80 80),Z1751,Z1751⟩,⟨(R u49 Z2587 49),Z6829,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3843,(R (R Z7545 u40 40) u64 64),(R u8 Z262 8)⟩,⟨Z1203,(R (R Z5364 u20 20) u84 84),Z1203,Z1203⟩,⟨Z1960,(R (R Z6347 u64 64) u80 80),Z1960,Z1960⟩,⟨(R (R Z2838 u103 103) u120 120),Z6982,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z492,Z4959,Z7702,Z492⟩,⟨Z1377,Z5636,Z1377,Z1377⟩,⟨Z2230,Z6513,Z2230,Z2230⟩,⟨(R u124 Z3089 124),(R Z7180 u40 40),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z605,Z5118,(R Z7847 u64 64),Z605⟩,⟨(R u93 Z1498 93),Z6012,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),(R Z6700 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3327,Z7330,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R Z7459 u80 80),(R u1 Z91 1)⟩,⟨Z1111,(R (R Z5267 u15 15) u79 79),Z1111,Z1111⟩,⟨(R (R Z1813 u97 97) u103 103),Z6216,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6850,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z299 u72 72),Z3877,(R Z7596 u64 64),(R Z299 u72 72)⟩,⟨Z1254,(R (R Z5411 u20 20) u84 84),Z1254,Z1254⟩,⟨(R u39 Z1990 39),Z6386,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2939 113),(R Z7038 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z510,Z5005,(R Z7743 u40 40),Z510⟩,⟨Z1407,Z5715,Z1407,Z1407⟩,⟨(R u44 Z2251 44),Z6548,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7217,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z695,Z5150,Z695,Z695⟩,⟨(R u93 Z1530 93),Z6054,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2435,Z6748,Z2435,Z2435⟩,⟨Z3393,Z7360,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3725,Z7489,(R u65 Z129 65)⟩,⟨Z1142,(R (R Z5312 u15 15) u79 79),Z1142,Z1142⟩,⟨Z1847,Z6278,Z1847,Z1847⟩,⟨Z2744,(R Z6882 u64 64),Z2744,Z2744⟩⟩,⟨⟨(R u8 Z361 8),Z4911,Z7643,(R u8 Z361 8)⟩,⟨Z1323,Z5463,Z1323,Z1323⟩,⟨(R u109 Z2115 109),Z6434,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2985 124),(R Z7073 u80 80),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z554,(R (R (R (R Z5057 u15 15) u20 20) u79 79) u84 84),(R Z7774 u40 40),Z554⟩,⟨(R u124 Z1443 124),Z5841,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2310 45),Z6592,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3233 u64 64),Z7259,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z796,(R (R (R (R Z5198 u15 15) u20 20) u79 79) u84 84),Z796,Z796⟩,⟨(R u93 Z1583 93),Z6090,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2511 113),Z6777,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3455,(R Z7397 u64 64),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R Z7424 u80 80),(R u65 Z24 65)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5224 u15 15) u79 79),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1657 u80 80),(R Z6138 u40 40),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2554 113),Z6813,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,Z7529,(R u65 Z221 65)⟩,⟨Z1183,(R (R Z5343 u20 20) u84 84),Z1183,Z1183⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6326 u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6944 u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z472,(R (R Z4940 u20 20) u84 84),Z7674,Z472⟩,⟨Z1356,Z5599,Z1356,Z1356⟩,⟨Z2187,Z6480,Z2187,Z2187⟩,⟨(R u124 Z3033 124),Z7133,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z577,(R (R Z5082 u20 20) u84 84),(R Z7808 u40 40),Z577⟩,⟨(R u93 Z1486 93),Z5984,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),(R Z6672 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3303 124),(R Z7305 u80 80),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R (R Z7443 u64 64) u80 80),(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),(R (R Z5247 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1759 u97 97),Z6184,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2591 49),Z6835,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z281,Z3852,Z7559,Z281⟩,⟨(R u56 Z1210 56),(R (R Z5377 u20 20) u84 84),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1965,Z6356,Z1965,Z1965⟩,⟨(R u56 Z2847 56),Z6995,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z498,Z4981,(R (R Z7711 u40 40) u64 64),Z498⟩,⟨Z1389,Z5653,Z1389,Z1389⟩,⟨Z2235,Z6518,Z2235,Z2235⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7192 u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5126,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),Z6020,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),(R Z6708 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3335,(R Z7335 u40 40),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R (R Z7464 u40 40) u80 80),(R u1 Z101 1)⟩,⟨Z1119,(R (R Z5276 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1818,Z6228,Z1818,Z1818⟩,⟨Z2681,(R Z6855 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u39 Z316 39),Z3881,Z7602,(R u39 Z316 39)⟩,⟨(R u93 Z1287 93),Z5432,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u39 Z2001 39) u40 40),(R Z6400 u64 64),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2965,(R Z7053 u80 80),Z2965,Z2965⟩⟩,⟨⟨Z522,Z5011,Z7754,Z522⟩,⟨Z1411,Z5724,Z1411,Z1411⟩,⟨(R (R u44 Z2263 44) u60 60),Z6556,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R Z3180 u64 64),Z7229,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z718 u80 80),Z5163,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1534 93),Z6062,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2482 u108 108),(R Z6756 u40 40),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3401,Z7367,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3732,Z7495,(R u8 Z146 8)⟩,⟨Z1146,(R (R Z5317 u20 20) u84 84),Z1146,Z1146⟩,⟨Z1854,(R Z6290 u64 64),Z1854,Z1854⟩,⟨(R u56 Z2750 56),(R Z6886 u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u8 Z370 8),Z4920,Z7648,(R u8 Z370 8)⟩,⟨Z1332,Z5474,Z1332,Z1332⟩,⟨(R Z2133 u97 97),Z6444,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2990,(R Z7078 u80 80),Z2990,Z2990⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z5061 u15 15) u79 79),Z7784,(R Z561 u79 79)⟩,⟨Z1451,Z5907,Z1451,Z1451⟩,⟨(R u109 Z2315 109),(R Z6606 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3242,Z7278,Z3242,Z3242⟩⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R (R (R Z5203 u15 15) u20 20) u79 79) u84 84),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1604 u79 79),(R Z6100 u64 64),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2522,(R Z6783 u80 80),Z2522,Z2522⟩,⟨Z3489,(R Z7401 u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3574,(R Z7429 u80 80),Z35⟩,⟨Z980,(R (R Z5229 u15 15) u79 79),Z980,Z980⟩,⟨Z1729,Z6152,Z1729,Z1729⟩,⟨(R u113 Z2558 113),Z6819,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z244,Z3799,Z7534,Z244⟩,⟨Z1194,(R (R Z5350 u20 20) u84 84),Z1194,Z1194⟩,⟨Z1943,(R Z6334 u80 80),Z1943,Z1943⟩,⟨Z2802,(R Z6951 u40 40),Z2802,Z2802⟩⟩,⟨⟨Z481,(R (R Z4945 u20 20) u84 84),(R Z7684 u64 64),Z481⟩,⟨Z1360,Z5607,Z1360,Z1360⟩,⟨(R u44 Z2194 44),Z6488,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3044,(R Z7146 u40 40),Z3044,Z3044⟩⟩,⟨⟨(R u44 Z581 44),Z5093,(R (R Z7814 u40 40) u64 64),(R u44 Z581 44)⟩,⟨(R u93 Z1490 93),Z5992,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),Z6682,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3317,Z7311,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R Z7450 u80 80),(R u65 Z67 65)⟩,⟨Z1095,(R (R Z5256 u15 15) u79 79),Z1095,Z1095⟩,⟨(R Z1763 u97 97),Z6196,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2605 113),(R Z6840 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z291,Z3857,(R Z7570 u40 40),Z291⟩,⟨(R u56 (R u8 Z1217 8) 56),(R (R Z5388 u20 20) u84 84),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z1969,Z6366,Z1969,Z1969⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),Z7004,(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩,⟨⟨Z502,Z4990,(R Z7733 u40 40),Z502⟩,⟨Z1393,Z5661,Z1393,Z1393⟩,⟨(R Z2239 u108 108),Z6528,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7199 u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5137,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1506 29),(R Z6028 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6716 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3351,(R Z7345 u40 40),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,(R Z7477 u80 80),(R u65 Z115 65)⟩,⟨Z1132,(R (R Z5284 u15 15) u79 79),Z1132,Z1132⟩,⟨(R u44 Z1826 44),Z6246,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2714 113),(R (R Z6862 u40 40) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3885,(R Z7622 u64 64),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1307,Z5437,Z1307,Z1307⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6412,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2971,Z7064,Z2971,Z2971⟩⟩,⟨⟨(R Z535 u15 15),Z5022,Z7761,(R Z535 u15 15)⟩,⟨Z1416,Z5737,Z1416,Z1416⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z6570 u40 40),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3198,Z7234,Z3198,Z3198⟩⟩,⟨⟨Z722,Z5177,Z722,Z722⟩,⟨(R u29 Z1554 29),(R Z6070 u40 40),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6765,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3417,(R (R Z7376 u40 40) u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3739,(R Z7504 u40 40),(R Z165 u20 20)⟩,⟨Z1155,(R (R Z5325 u20 20) u84 84),Z1155,Z1155⟩,⟨Z1863,(R Z6300 u80 80),Z1863,Z1863⟩,⟨Z2770,Z6897,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4924 u15 15) u79 79),Z7654,(R u1 Z408 1)⟩,⟨Z1342,Z5508,Z1342,Z1342⟩,⟨(R u44 Z2152 44),Z6452,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3018,Z7083,Z3018,Z3018⟩⟩,⟨⟨Z565,(R (R Z5066 u15 15) u79 79),Z7789,Z565⟩,⟨(R Z1460 u84 84),Z5960,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2319 109),(R Z6614 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3258,(R Z7292 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z927,(R (R Z5209 u15 15) u79 79),Z927,Z927⟩,⟨(R Z1628 u64 64),(R Z6110 u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2526 49),(R Z6788 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3498,(R Z7406 u80 80),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3527,(R (R Z7415 u40 40) u80 80),(R u1 Z5 1)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5215 u15 15) u79 79),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1637,Z6122,Z1637,Z1637⟩,⟨(R u49 Z2531 49),Z6795,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3761,Z7510,(R (R Z190 u72 72) u84 84)⟩,⟨Z1172,(R (R Z5331 u20 20) u84 84),Z1172,Z1172⟩,⟨(R Z1870 u108 108),(R Z6308 u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2781 u120 120),Z6923,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4931 u15 15) u79 79),(R Z7659 u64 64),(R u65 Z446 65)⟩,⟨Z1348,Z5535,Z1348,Z1348⟩,⟨Z2179,(R Z6462 u40 40),Z2179,Z2179⟩,⟨(R Z3024 u60 60),(R Z7110 u40 40),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z570,(R (R Z5073 u20 20) u84 84),(R Z7795 u64 64),Z570⟩,⟨(R u29 Z1474 29),(R Z5970 u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),(R (R Z6628 u40 40) u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3291 124),(R Z7297 u80 80),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3586,(R Z7434 u80 80),(R u1 Z40 1)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5236 u15 15) u79 79),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1737 u33 33),(R Z6166 u64 64),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2578 49),Z6826,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3829,(R Z7542 u40 40),(R u8 Z258 8)⟩,⟨Z1199,(R (R Z5356 u20 20) u84 84),Z1199,Z1199⟩,⟨Z1954,(R Z6343 u80 80),Z1954,Z1954⟩,⟨(R Z2835 u120 120),(R Z6974 u40 40),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z488,Z4953,(R Z7696 u64 64),Z488⟩,⟨Z1370,Z5623,Z1370,Z1370⟩,⟨Z2209,(R Z6502 u40 40),Z2209,Z2209⟩,⟨(R u124 Z3083 124),(R Z7169 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z593,Z5114,(R Z7842 u64 64),Z593⟩,⟨(R u93 Z1495 93),Z6006,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z6694,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3324,Z7322,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3635,(R Z7456 u80 80),Z88⟩,⟨Z1106,(R (R Z5262 u15 15) u79 79),Z1106,Z1106⟩,⟨Z1800,Z6210,Z1800,Z1800⟩,⟨(R u113 Z2616 113),Z6846,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3874,Z7588,(R Z296 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5403 u20 20) u84 84),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1975,Z6380,Z1975,Z1975⟩,⟨(R u113 Z2927 113),(R Z7026 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z507,Z5001,Z7739,Z507⟩,⟨Z1402,Z5692,Z1402,Z1402⟩,⟨(R u44 Z2246 44),(R Z6538 u40 40),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7207 u40 40),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z682,Z5143,Z682,Z682⟩,⟨(R u93 Z1527 93),(R Z6044 u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),(R Z6733 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3366,(R Z7352 u64 64),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R (R Z7485 u64 64) u80 80),(R u65 Z126 65)⟩,⟨Z1138,(R (R Z5301 u15 15) u79 79),Z1138,Z1138⟩,⟨Z1834,(R Z6264 u40 40),Z1834,Z1834⟩,⟨Z2734,(R Z6877 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z356 8),Z4908,Z7637,(R u8 Z356 8)⟩,⟨Z1318,Z5455,Z1318,Z1318⟩,⟨(R u45 Z2084 45),Z6428,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2979,(R Z7070 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z546,Z5045,(R Z7771 u40 40),Z546⟩,⟨(R (R Z1439 u20 20) u60 60),Z5778,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2301 45),Z6584,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3209,Z7248,Z3209,Z3209⟩⟩,⟨⟨Z793,(R (R (R (R Z5195 u15 15) u20 20) u79 79) u84 84),Z793,Z793⟩,⟨(R u29 Z1568 29),Z6084,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2506 113),(R Z6771 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3451,(R Z7391 u64 64),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3534,(R Z7421 u80 80),(R u65 Z19 65)⟩,⟨Z954,(R (R Z5221 u15 15) u79 79),Z954,Z954⟩,⟨Z1654,Z6132,Z1654,Z1654⟩,⟨(R u113 Z2551 113),Z6806,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z194,Z3765,Z7522,Z194⟩,⟨Z1180,(R (R Z5340 u20 20) u84 84),Z1180,Z1180⟩,⟨(R u109 Z1905 109),(R Z6316 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2785,(R Z6934 u80 80),Z2785,Z2785⟩⟩,⟨⟨Z459,(R (R Z4937 u20 20) u84 84),(R Z7664 u40 40),Z459⟩,⟨Z1353,Z5592,Z1353,Z1353⟩,⟨(R Z2184 u108 108),Z6474,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3030 124),Z7124,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z5078 u20 20) u84 84),(R Z7805 u40 40),(R u44 Z574 44)⟩,⟨(R u29 Z1483 29),Z5978,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,Z6664,Z2329,Z2329⟩,⟨(R u124 Z3297 124),(R Z7302 u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,(R Z7439 u80 80),(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),(R (R Z5241 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1752,(R Z6176 u80 80),Z1752,Z1752⟩,⟨(R u49 Z2588 49),Z6830,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3847,Z7552,(R u8 Z263 8)⟩,⟨(R u8 Z1204 8),(R (R Z5372 u20 20) u84 84),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1961,(R (R Z6348 u64 64) u80 80),Z1961,Z1961⟩,⟨(R Z2839 u103 103),Z6983,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z495,Z4964,Z7703,Z495⟩,⟨Z1380,Z5637,Z1380,Z1380⟩,⟨Z2231,Z6514,Z2231,Z2231⟩,⟨(R u124 Z3091 124),(R Z7187 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5120,(R Z7848 u64 64),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1499 93),Z6014,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),Z6702,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3328,(R Z7331 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R (R Z7460 u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z1114,(R (R Z5268 u15 15) u79 79),Z1114,Z1114⟩,⟨(R (R Z1814 u97 97) u103 103),Z6218,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u124 Z2662 124),Z6851,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z300,Z3878,(R Z7597 u40 40),Z300⟩,⟨(R u29 Z1255 29),Z5418,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1994 39),Z6388,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2942,Z7041,Z2942,Z2942⟩⟩,⟨⟨Z511,Z5006,(R Z7745 u40 40),Z511⟩,⟨Z1408,Z5716,Z1408,Z1408⟩,⟨(R u44 Z2253 44),Z6550,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7218,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z696,Z5155,Z696,Z696⟩,⟨(R u93 Z1531 93),Z6056,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z6749 u80 80),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3395,(R Z7361 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3726,Z7491,(R u65 Z130 65)⟩,⟨Z1143,(R (R Z5313 u20 20) u84 84),Z1143,Z1143⟩,⟨Z1848,Z6280,Z1848,Z1848⟩,⟨(R u56 Z2745 56),(R Z6883 u64 64),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u8 Z364 8),Z4915,(R Z7644 u40 40),(R u8 Z364 8)⟩,⟨Z1327,Z5464,Z1327,Z1327⟩,⟨(R u109 Z2116 109),Z6436,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2986 124),(R (R Z7074 u40 40) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z558,(R (R Z5058 u15 15) u79 79),(R (R Z7775 u40 40) u64 64),Z558⟩,⟨Z1445,Z5842,Z1445,Z1445⟩,⟨(R u45 Z2312 45),Z6594,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3234 u64 64),Z7260,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u8 Z797 8),(R (R (R (R Z5199 u15 15) u20 20) u79 79) u84 84),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u93 Z1590 93),Z6092,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),(R Z6778 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3456,(R Z7398 u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3543,(R Z7425 u80 80),(R u65 Z25 65)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5225 u15 15) u79 79),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1658 u80 80),(R Z6140 u40 40),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2555 113),Z6816,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R Z7530 u64 64),(R u65 Z227 65)⟩,⟨Z1184,(R (R Z5345 u20 20) u84 84),Z1184,Z1184⟩,⟨Z1924,(R Z6328 u80 80),Z1924,Z1924⟩,⟨(R u56 Z2796 56),(R (R Z6945 u64 64) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z475,(R (R Z4941 u20 20) u84 84),Z7679,Z475⟩,⟨Z1357,Z5601,Z1357,Z1357⟩,⟨(R Z2188 u108 108),Z6482,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3034 124),Z7139,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z5086 u20 20) u84 84),(R Z7809 u40 40),(R u44 Z578 44)⟩,⟨(R u93 Z1487 93),Z5986,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),Z6676,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3306,(R (R Z7306 u64 64) u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R Z7444 u80 80),(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),(R (R Z5249 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1760 u97 97),Z6185,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2602 113),Z6837,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z282,Z3854,(R Z7560 u64 64),Z282⟩,⟨(R u56 (R u8 Z1211 8) 56),(R (R Z5380 u20 20) u84 84),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z1966,Z6360,Z1966,Z1966⟩,⟨(R u56 Z2853 56),Z6996,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z499,Z4982,Z7725,Z499⟩,⟨Z1390,Z5654,Z1390,Z1390⟩,⟨(R Z2236 u108 108),Z6520,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3100 124),(R Z7193 u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5127,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),Z6022,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2365 109),(R Z6710 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3337,Z7341,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,(R (R Z7465 u40 40) u80 80),(R u1 Z102 1)⟩,⟨Z1122,(R (R Z5278 u15 15) u79 79),Z1122,Z1122⟩,⟨(R u44 Z1820 44),(R Z6232 u64 64),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2682 49),(R Z6857 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3882,(R Z7606 u40 40),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1292 93),Z5433,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,Z6402,Z2067,Z2067⟩,⟨(R Z2968 u60 60),Z7057,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z528,Z5014,Z7757,Z528⟩,⟨Z1412,Z5732,Z1412,Z1412⟩,⟨(R u44 Z2264 44),Z6560,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R Z3181 u64 64),(R Z7230 u40 40),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z719 u80 80),Z5164,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1535 93),Z6064,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6759,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3410,(R Z7369 u64 64),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3733,Z7501,(R u8 Z148 8)⟩,⟨Z1147,(R (R Z5318 u20 20) u84 84),Z1147,Z1147⟩,⟨Z1856,(R Z6292 u64 64),Z1856,Z1856⟩,⟨Z2754,Z6889,Z2754,Z2754⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),(R (R (R (R Z4921 u15 15) u20 20) u79 79) u84 84),Z7650,(R (R u8 Z376 8) u40 40)⟩,⟨Z1335,Z5479,Z1335,Z1335⟩,⟨Z2136,(R Z6446 u64 64),Z2136,Z2136⟩,⟨Z2991,(R Z7079 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z562,(R (R Z5062 u15 15) u79 79),Z7785,Z562⟩,⟨(R u124 Z1452 124),Z5954,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2316 109),(R Z6608 u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3244,Z7281,Z3244,Z3244⟩⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R (R (R Z5206 u15 15) u20 20) u79 79) u84 84),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1606,Z6102,Z1606,Z1606⟩,⟨(R u49 Z2523 49),(R Z6784 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3493,(R Z7402 u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3575,(R Z7430 u80 80),(R u1 Z36 1)⟩,⟨Z981,(R (R Z5230 u15 15) u79 79),Z981,Z981⟩,⟨(R Z1733 u33 33),Z6154,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨Z2574,Z6820,Z2574,Z2574⟩⟩,⟨⟨Z247,Z3800,Z7537,Z247⟩,⟨Z1195,(R (R Z5351 u20 20) u84 84),Z1195,Z1195⟩,⟨(R Z1947 u40 40),(R Z6336 u80 80),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u39 Z2807 39),Z6953,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z482,(R (R Z4946 u20 20) u84 84),Z7688,Z482⟩,⟨Z1362,Z5610,Z1362,Z1362⟩,⟨(R u44 Z2197 44),(R Z6489 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3051,(R Z7148 u40 40),Z3051,Z3051⟩⟩,⟨⟨Z582,Z5095,(R (R Z7816 u40 40) u64 64),Z582⟩,⟨(R u93 Z1491 93),Z5994,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),Z6684,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3318,(R Z7312 u40 40),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R Z7451 u80 80),(R u65 Z68 65)⟩,⟨Z1096,(R (R Z5257 u15 15) u79 79),Z1096,Z1096⟩,⟨Z1765,Z6198,Z1765,Z1765⟩,⟨(R u113 Z2612 113),Z6842,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z292,Z3861,Z7573,Z292⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (R Z5397 u20 20) u84 84),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z1971,Z6368,Z1971,Z1971⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),Z7007,(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨Z503,Z4991,Z7735,Z503⟩,⟨Z1394,Z5666,Z1394,Z1394⟩,⟨(R Z2240 u108 108),(R Z6530 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7200 u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5138,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),Z6030,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),Z6719,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3352,Z7347,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,(R (R Z7478 u64 64) u80 80),(R u65 Z116 65)⟩,⟨Z1133,(R (R Z5292 u15 15) u79 79),Z1133,Z1133⟩,⟨(R u44 Z1827 44),Z6248,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2719 113),Z6869,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3886,Z7625,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1309,Z5441,Z1309,Z1309⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6414,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z2972 u60 60),Z7066,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z536,Z5023,(R Z7762 u64 64),Z536⟩,⟨Z1419,Z5738,Z1419,Z1419⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z6572 u40 40),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3205,Z7238,Z3205,Z3205⟩⟩,⟨⟨(R u8 Z788 8),Z5182,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u29 Z1555 29),(R Z6072 u40 40),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),Z6766,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3418,Z7383,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z176,Z3741,Z7506,Z176⟩,⟨Z1158,(R (R Z5326 u20 20) u84 84),Z1158,Z1158⟩,⟨(R Z1865 u108 108),(R Z6301 u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2777,Z6907,Z2777,Z2777⟩⟩,⟨⟨Z429,(R (R Z4925 u15 15) u79 79),Z7655,Z429⟩,⟨Z1343,Z5521,Z1343,Z1343⟩,⟨Z2156,Z6454,Z2156,Z2156⟩,⟨(R Z3020 u60 60),(R Z7087 u40 40),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z566,(R (R Z5067 u15 15) u79 79),(R Z7790 u64 64),Z566⟩,⟨(R u29 Z1468 29),Z5962,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),(R Z6616 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3259,(R Z7293 u80 80),Z3259,Z3259⟩⟩,⟨⟨Z929,(R (R Z5210 u15 15) u79 79),Z929,Z929⟩,⟨(R Z1629 u64 64),Z6114,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2527 49),(R Z6789 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3500,(R Z7409 u80 80),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3528,(R Z7417 u80 80),(R u1 Z9 1)⟩,⟨(R Z934 u81 81),(R (R Z5216 u15 15) u79 79),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1643,Z6124,Z1643,Z1643⟩,⟨(R u49 Z2532 49),(R Z6798 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3762,(R Z7511 u64 64),(R Z191 u84 84)⟩,⟨Z1173,(R (R Z5333 u20 20) u84 84),Z1173,Z1173⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6310 u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2782 u120 120),(R Z6924 u40 40),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4932 u15 15) u79 79),(R Z7661 u40 40),(R u65 Z447 65)⟩,⟨Z1349,Z5558,Z1349,Z1349⟩,⟨Z2180,(R Z6464 u40 40),Z2180,Z2180⟩,⟨(R u124 Z3026 124),Z7114,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z571,(R (R Z5075 u20 20) u84 84),(R Z7796 u64 64),Z571⟩,⟨(R u29 Z1475 29),(R Z5972 u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2325 109),Z6654,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3293,(R Z7298 u80 80),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3587,(R Z7435 u80 80),(R u1 Z41 1)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5237 u15 15) u79 79),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1749,(R Z6168 u64 64),Z1749,Z1749⟩,⟨(R u49 Z2579 49),Z6827,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z259 8),Z3830,(R Z7543 u40 40),(R u8 Z259 8)⟩,⟨Z1200,(R (R Z5357 u20 20) u84 84),Z1200,Z1200⟩,⟨Z1956,(R (R Z6345 u64 64) u80 80),Z1956,Z1956⟩,⟨(R (R Z2836 u103 103) u120 120),Z6976,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z489,Z4955,(R Z7697 u40 40),Z489⟩,⟨Z1374,Z5624,Z1374,Z1374⟩,⟨Z2215,(R Z6504 u40 40),Z2215,Z2215⟩,⟨(R u124 Z3085 124),(R Z7173 u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z594,Z5116,Z7844,Z594⟩,⟨(R u93 Z1496 93),Z6008,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),Z6696,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3325,Z7323,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R Z7457 u80 80),(R u1 Z89 1)⟩,⟨Z1107,(R (R Z5263 u15 15) u79 79),Z1107,Z1107⟩,⟨Z1801,Z6212,Z1801,Z1801⟩,⟨(R u113 Z2617 113),(R Z6847 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3875,Z7591,(R Z297 u72 72)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z5406 u20 20) u84 84),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1976,Z6382,Z1976,Z1976⟩,⟨(R u113 Z2928 113),Z7029,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z508,Z5002,(R Z7740 u64 64),Z508⟩,⟨Z1403,Z5707,Z1403,Z1403⟩,⟨(R u44 Z2247 44),(R Z6540 u40 40),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7209,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z693,Z5146,Z693,Z693⟩,⟨(R u93 Z1528 93),Z6046,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2411 109),Z6743,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3375,Z7353,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,(R Z7486 u80 80),(R u65 Z127 65)⟩,⟨Z1139,(R (R Z5302 u15 15) u79 79),Z1139,Z1139⟩,⟨(R u44 Z1838 44),Z6272,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u56 Z2736 56),Z6879,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u8 Z358 8),Z4909,Z7638,(R u8 Z358 8)⟩,⟨Z1321,Z5457,Z1321,Z1321⟩,⟨(R u45 Z2090 45),Z6430,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2983 124),(R Z7071 u80 80),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z547,Z5046,(R Z7772 u40 40),Z547⟩,⟨Z1440,Z5800,Z1440,Z1440⟩,⟨(R u45 Z2303 45),Z6586,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3211,Z7251,Z3211,Z3211⟩⟩,⟨⟨(R u8 Z794 8),(R (R (R (R Z5196 u15 15) u20 20) u79 79) u84 84),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u93 Z1580 93),Z6086,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z6774,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3452,Z7395,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,(R (R Z7422 u64 64) u80 80),(R u65 Z20 65)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5222 u15 15) u79 79),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1655 u80 80),Z6134,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2552 113),Z6807,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R Z7523 u40 40),(R u1 Z195 1)⟩,⟨Z1181,(R (R Z5341 u20 20) u84 84),Z1181,Z1181⟩,⟨(R u109 Z1906 109),(R (R Z6318 u40 40) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2786 u120 120),(R (R Z6938 u40 40) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z465,(R (R Z4938 u20 20) u84 84),(R Z7665 u40 40),Z465⟩,⟨Z1354,Z5597,Z1354,Z1354⟩,⟨(R Z2185 u108 108),Z6476,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3031 124),Z7128,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z5079 u20 20) u84 84),(R Z7806 u40 40),(R u44 Z575 44)⟩,⟨(R u93 Z1484 93),Z5980,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z6668,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3300,(R Z7303 u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R Z7440 u80 80),(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),(R (R Z5245 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1755,Z6178,Z1755,Z1755⟩,⟨(R u49 Z2589 49),(R Z6831 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z267,Z3849,Z7555,Z267⟩,⟨(R u56 Z1205 56),(R (R Z5375 u20 20) u84 84),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1962,Z6352,Z1962,Z1962⟩,⟨(R u56 Z2841 56),Z6987,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z496,Z4965,(R Z7704 u64 64),Z496⟩,⟨Z1383,Z5642,Z1383,Z1383⟩,⟨Z2232,Z6515,Z2232,Z2232⟩,⟨(R u124 Z3093 124),(R Z7190 u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5121,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1500,Z6016,Z1500,Z1500⟩,⟨(R u109 Z2362 109),Z6704,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3331,Z7332,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3644,(R (R Z7462 u40 40) u80 80),(R u1 Z99 1)⟩,⟨Z1116,(R (R Z5271 u15 15) u79 79),Z1116,Z1116⟩,⟨(R Z1815 u97 97),Z6220,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u124 Z2668 124),Z6853,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u39 (R u8 Z304 8) 39),Z3879,Z7599,(R u39 (R u8 Z304 8) 39)⟩,⟨(R u93 Z1281 93),Z5429,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1996 39),Z6392,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2946,Z7044,Z2946,Z2946⟩⟩,⟨⟨Z512,Z5007,(R Z7746 u40 40),Z512⟩,⟨Z1409,Z5718,Z1409,Z1409⟩,⟨(R u44 Z2255 44),Z6552,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3158,Z7221,Z3158,Z3158⟩⟩,⟨⟨Z714,Z5156,Z714,Z714⟩,⟨(R u93 Z1532 93),Z6058,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2469,Z6752,Z2469,Z2469⟩,⟨Z3397,(R Z7362 u40 40),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z139,Z3729,Z7492,Z139⟩,⟨Z1144,(R (R Z5314 u20 20) u84 84),Z1144,Z1144⟩,⟨Z1850,Z6284,Z1850,Z1850⟩,⟨(R u56 Z2748 56),Z6884,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u8 Z365 8),Z4916,Z7646,(R u8 Z365 8)⟩,⟨Z1329,Z5467,Z1329,Z1329⟩,⟨(R u109 Z2121 109),Z6440,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2987 124),(R Z7076 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z5059 u15 15) u79 79),Z7782,(R Z559 u79 79)⟩,⟨(R u124 Z1446 124),Z5852,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2313 109),Z6596,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3235 u64 64),(R Z7266 u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z883,(R (R (R (R Z5201 u15 15) u20 20) u79 79) u84 84),Z883,Z883⟩,⟨(R u93 Z1592 93),Z6094,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),(R Z6781 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3458,(R Z7399 u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,(R (R Z7426 u40 40) u80 80),(R u65 Z28 65)⟩,⟨(R Z962 u17 17),(R (R Z5226 u15 15) u79 79),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1712,Z6148,Z1712,Z1712⟩,⟨(R u113 Z2556 113),(R Z6817 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3794,(R Z7531 u40 40),(R u65 Z233 65)⟩,⟨Z1191,(R (R Z5346 u20 20) u84 84),Z1191,Z1191⟩,⟨Z1931,(R Z6330 u80 80),Z1931,Z1931⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6947,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z476,(R (R Z4942 u20 20) u84 84),Z7680,Z476⟩,⟨Z1358,Z5602,Z1358,Z1358⟩,⟨Z2189,Z6484,Z2189,Z2189⟩,⟨(R u124 Z3035 124),Z7141,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z579,Z5089,(R Z7810 u40 40),Z579⟩,⟨(R u93 Z1488 93),Z5988,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),Z6678,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3309 124),Z7308,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R (R Z7445 u40 40) u80 80),(R u65 Z65 65)⟩,⟨(R u93 Z1083 93),(R (R Z5251 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1761 u97 97),Z6186,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2603 113),(R Z6838 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,Z3855,(R Z7563 u64 64),Z283⟩,⟨(R u8 Z1215 8),(R (R Z5381 u20 20) u84 84),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1967,Z6362,Z1967,Z1967⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z7001 u40 40),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z500,Z4984,(R Z7726 u64 64),Z500⟩,⟨Z1391,Z5656,Z1391,Z1391⟩,⟨(R Z2237 u108 108),Z6524,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7194 u40 40) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z618,Z5129,Z618,Z618⟩,⟨(R u29 Z1504 29),Z6024,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,(R Z6712 u64 64),Z2382,Z2382⟩,⟨Z3339,Z7343,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3671,(R (R Z7466 u40 40) u80 80),(R u1 Z103 1)⟩,⟨Z1124,(R (R Z5279 u15 15) u79 79),Z1124,Z1124⟩,⟨Z1821,Z6240,Z1821,Z1821⟩,⟨(R u113 Z2708 113),(R Z6858 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3883,(R Z7610 u40 40),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1293 93),Z5434,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6404,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2969 u60 60),Z7059,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z533 u15 15),Z5015,(R Z7758 u64 64),(R Z533 u15 15)⟩,⟨Z1413,Z5733,Z1413,Z1413⟩,⟨(R (R u44 Z2265 44) u60 60),Z6564,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R Z3182 u64 64),Z7232,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z720 u80 80),Z5172,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1536 93),Z6066,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6763 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3412,(R Z7371 u40 40),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3735,Z7502,(R u8 Z152 8)⟩,⟨Z1148,(R (R Z5320 u20 20) u84 84),Z1148,Z1148⟩,⟨Z1857,(R Z6294 u80 80),Z1857,Z1857⟩,⟨Z2768,(R Z6893 u40 40),Z2768,Z2768⟩⟩,⟨⟨(R (R u8 Z377 8) u40 40),(R (R Z4922 u15 15) u79 79),(R Z7651 u64 64),(R (R u8 Z377 8) u40 40)⟩,⟨Z1336,Z5480,Z1336,Z1336⟩,⟨(R u44 Z2150 44),(R Z6448 u64 64),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2997,(R Z7080 u80 80),Z2997,Z2997⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z5063 u15 15) u79 79),(R Z7786 u64 64),(R Z563 u79 79)⟩,⟨(R u124 Z1455 124),Z5956,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2317 109),(R Z6610 u40 40),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3246,Z7285,Z3246,Z3246⟩⟩,⟨⟨(R Z908 u17 17),(R (R (R (R Z5207 u15 15) u20 20) u79 79) u84 84),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1623,Z6106,Z1623,Z1623⟩,⟨(R u49 Z2524 49),(R (R Z6785 u40 40) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3495,(R (R Z7403 u40 40) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3581,(R Z7431 u80 80),(R u1 Z37 1)⟩,⟨Z982,(R (R Z5233 u15 15) u79 79),Z982,Z982⟩,⟨(R Z1734 u33 33),Z6156,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2575,(R Z6821 u40 40),Z2575,Z2575⟩⟩,⟨⟨(R u8 Z249 8),Z3823,(R Z7538 u64 64),(R u8 Z249 8)⟩,⟨Z1196,(R (R Z5352 u20 20) u84 84),Z1196,Z1196⟩,⟨(R Z1948 u40 40),(R Z6340 u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2828,Z6962,Z2828,Z2828⟩⟩,⟨⟨Z483,(R (R Z4947 u20 20) u84 84),(R Z7689 u40 40),Z483⟩,⟨Z1365,Z5615,Z1365,Z1365⟩,⟨(R u44 Z2198 44),(R Z6490 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3079 124),(R (R Z7151 u40 40) u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u44 Z583 44),Z5101,Z7834,(R u44 Z583 44)⟩,⟨(R u93 Z1492 93),Z5996,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),(R Z6688 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3319,Z7318,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R (R Z7452 u64 64) u80 80),(R u65 Z69 65)⟩,⟨Z1098,(R (R Z5258 u15 15) u79 79),Z1098,Z1098⟩,⟨(R u39 Z1770 39),Z6200,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2613 113),Z6843,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z293,Z3866,Z7574,Z293⟩,⟨Z1229,(R (R Z5398 u20 20) u84 84),Z1229,Z1229⟩,⟨Z1972,(R Z6370 u40 40),Z1972,Z1972⟩,⟨(R u49 Z2895 49),(R Z7008 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z504,Z4992,Z7736,Z504⟩,⟨Z1395,Z5670,Z1395,Z1395⟩,⟨Z2241,(R Z6532 u64 64),Z2241,Z2241⟩,⟨Z3105,(R (R Z7201 u64 64) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5139,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),Z6034,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6723 u40 40),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3355,Z7349,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3679,(R Z7480 u80 80),(R u65 Z117 65)⟩,⟨Z1134,(R (R Z5293 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1828,Z6252,Z1828,Z1828⟩,⟨(R u113 Z2720 113),(R Z6873 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4904 u15 15) u79 79),Z7633,(R (R Z352 u79 79) u103 103)⟩,⟨Z1310,Z5443,Z1310,Z1310⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6416,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2973 124),(R Z7067 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z537 u15 15),Z5028,Z7764,(R Z537 u15 15)⟩,⟨Z1425,Z5745,Z1425,Z1425⟩,⟨(R u45 Z2297 45),Z6578,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3206,Z7239,Z3206,Z3206⟩⟩,⟨⟨Z790,Z5192,Z790,Z790⟩,⟨(R u29 Z1557 29),Z6078,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2492 49),Z6767,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3422,Z7386,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z182,Z3756,Z7507,Z182⟩,⟨Z1165,(R (R Z5328 u20 20) u84 84),Z1165,Z1165⟩,⟨(R Z1866 u108 108),(R Z6302 u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2778,Z6908,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4926 u15 15) u79 79),Z7656,(R u65 Z434 65)⟩,⟨Z1344,Z5523,Z1344,Z1344⟩,⟨Z2170,Z6456,Z2170,Z2170⟩,⟨(R Z3021 u60 60),Z7098,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z567,(R (R Z5068 u15 15) u79 79),Z7792,Z567⟩,⟨(R u29 Z1470 29),Z5964,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),(R Z6620 u40 40),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3260,(R Z7294 u80 80),Z3260,Z3260⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5211 u15 15) u79 79),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1630 u64 64),Z6116,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2528 49),(R Z6791 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3503,(R Z7411 u80 80),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3530,(R Z7418 u80 80),(R u1 Z12 1)⟩,⟨Z936,(R (R Z5217 u15 15) u79 79),Z936,Z936⟩,⟨Z1650,Z6128,Z1650,Z1650⟩,⟨(R u113 Z2549 113),Z6801,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3763,Z7513,(R (R Z192 u72 72) u84 84)⟩,⟨Z1175,(R (R Z5334 u20 20) u84 84),Z1175,Z1175⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z6312 u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2783 u120 120),Z6927,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4935 u15 15) u79 79),(R Z7662 u40 40),(R u65 Z452 65)⟩,⟨Z1350,Z5566,Z1350,Z1350⟩,⟨Z2182,Z6470,Z2182,Z2182⟩,⟨(R u124 Z3028 124),(R Z7117 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u44 Z572 44),(R (R Z5076 u20 20) u84 84),(R Z7803 u40 40),(R u44 Z572 44)⟩,⟨(R u29 Z1476 29),Z5974,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),Z6656,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3294,(R (R Z7299 u40 40) u80 80),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R (R Z7436 u40 40) u80 80),(R u1 Z42 1)⟩,⟨(R Z988 u81 81),(R (R Z5238 u15 15) u79 79),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1750,Z6172,Z1750,Z1750⟩,⟨(R u49 Z2586 49),(R Z6828 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3841,(R Z7544 u40 40),(R u8 Z261 8)⟩,⟨Z1201,(R (R Z5363 u20 20) u84 84),Z1201,Z1201⟩,⟨Z1957,(R (R Z6346 u64 64) u80 80),Z1957,Z1957⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6981 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z491,Z4956,Z7699,Z491⟩,⟨Z1375,Z5632,Z1375,Z1375⟩,⟨Z2229,Z6512,Z2229,Z2229⟩,⟨(R u124 Z3087 124),Z7177,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z599,Z5117,Z7846,Z599⟩,⟨(R u93 Z1497 93),Z6010,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),(R Z6698 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3326,Z7329,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R Z7458 u80 80),(R u1 Z90 1)⟩,⟨Z1108,(R (R Z5266 u15 15) u79 79),Z1108,Z1108⟩,⟨(R (R Z1812 u97 97) u103 103),Z6214,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2628,(R Z6848 u40 40),Z2628,Z2628⟩⟩,⟨⟨Z298,Z3876,Z7592,Z298⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z5407 u20 20) u84 84),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u39 Z1989 39),Z6384,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2933 113),(R Z7033 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z509,Z5003,(R Z7742 u40 40),Z509⟩,⟨Z1406,Z5710,Z1406,Z1406⟩,⟨(R u44 Z2249 44),Z6546,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7215,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z694,Z5147,Z694,Z694⟩,⟨(R u93 Z1529 93),Z6048,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2420 109),Z6744,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3376,Z7357,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R (R Z7488 u64 64) u80 80),(R u65 Z128 65)⟩,⟨Z1140,(R (R Z5306 u15 15) u79 79),Z1140,Z1140⟩,⟨Z1845,Z6274,Z1845,Z1845⟩,⟨Z2742,(R Z6880 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R u8 Z359 8),Z4910,(R Z7642 u64 64),(R u8 Z359 8)⟩,⟨Z1322,Z5462,Z1322,Z1322⟩,⟨(R u109 Z2110 109),Z6432,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2984 124),(R Z7072 u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z548,Z5056,(R Z7773 u40 40),Z548⟩,⟨Z1442,Z5816,Z1442,Z1442⟩,⟨(R u45 Z2305 45),Z6588,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3232 u64 64),Z7255,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u8 Z795 8),(R (R (R (R Z5197 u15 15) u20 20) u79 79) u84 84),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u93 Z1581 93),Z6088,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z6775,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3454,(R Z7396 u64 64),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3538,(R Z7423 u80 80),(R u65 Z21 65)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5223 u15 15) u79 79),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R Z1656 u80 80),Z6136,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2553 113),Z6812,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z218,Z3771,Z7525,Z218⟩,⟨Z1182,(R (R Z5342 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u109 Z1917 109),(R (R Z6320 u40 40) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,(R Z6941 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z471,(R (R Z4939 u20 20) u84 84),Z7673,Z471⟩,⟨Z1355,Z5598,Z1355,Z1355⟩,⟨(R Z2186 u108 108),Z6478,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3032 124),Z7131,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z576,(R (R Z5081 u20 20) u84 84),(R (R Z7807 u40 40) u64 64),Z576⟩,⟨(R u93 Z1485 93),Z5982,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),(R Z6670 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3302 124),(R Z7304 u80 80),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,(R Z7442 u80 80),(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),(R (R Z5246 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1756,Z6180,Z1756,Z1756⟩,⟨(R u49 Z2590 49),Z6834,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z272,Z3850,(R Z7556 u64 64),Z272⟩,⟨(R u8 Z1209 8),(R (R Z5376 u20 20) u84 84),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1963,Z6354,Z1963,Z1963⟩,⟨(R u56 Z2844 56),Z6992,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z497,Z4980,(R Z7706 u40 40),Z497⟩,⟨Z1388,Z5652,Z1388,Z1388⟩,⟨Z2233,Z6516,Z2233,Z2233⟩,⟨(R u124 Z3096 124),(R Z7191 u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z615 u108 108),Z5125,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1501 29),Z6018,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),(R Z6706 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3333,Z7334,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3647,(R (R Z7463 u40 40) u80 80),(R u1 Z100 1)⟩,⟨Z1117,(R (R Z5275 u15 15) u79 79),Z1117,Z1117⟩,⟨(R (R Z1817 u97 97) u103 103),Z6224,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6854,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3880,Z7601,(R u39 (R u8 Z310 8) 39)⟩,⟨(R u93 Z1286 93),Z5430,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u39 Z1998 39) u40 40),Z6396,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨Z2953,Z7049,Z2953,Z2953⟩⟩,⟨⟨Z516,Z5010,(R (R Z7747 u40 40) u64 64),Z516⟩,⟨Z1410,Z5723,Z1410,Z1410⟩,⟨(R u44 Z2260 44),Z6554,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R Z3179 u64 64),Z7227,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z715,Z5158,Z715,Z715⟩,⟨(R u93 Z1533 93),Z6060,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2475,Z6753,Z2475,Z2475⟩,⟨Z3399,Z7364,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z141,Z3730,(R Z7493 u40 40),Z141⟩,⟨Z1145,(R (R Z5316 u20 20) u84 84),Z1145,Z1145⟩,⟨Z1851,Z6288,Z1851,Z1851⟩,⟨(R u56 Z2749 56),Z6885,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u8 Z367 8),Z4919,Z7647,(R u8 Z367 8)⟩,⟨Z1330,Z5472,Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z6442,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2988 124),(R Z7077 u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z5060 u15 15) u79 79),Z7783,(R Z560 u79 79)⟩,⟨(R u124 Z1449 124),Z5890,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2314 109),(R Z6600 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3237,(R Z7267 u40 40),Z3237,Z3237⟩⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R (R (R Z5202 u15 15) u20 20) u79 79) u84 84),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u93 Z1594 93),(R Z6098 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6782 u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3488,(R Z7400 u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3566,(R Z7428 u80 80),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z979,(R (R Z5228 u15 15) u79 79),Z979,Z979⟩,⟨Z1723,Z6150,Z1723,Z1723⟩,⟨(R u113 Z2557 113),Z6818,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3797,Z7533,(R u65 Z239 65)⟩,⟨Z1193,(R (R Z5347 u20 20) u84 84),Z1193,Z1193⟩,⟨Z1942,(R Z6332 u80 80),Z1942,Z1942⟩,⟨(R u39 Z2801 39),Z6949,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z478,(R (R Z4943 u20 20) u84 84),Z7683,Z478⟩,⟨Z1359,Z5606,Z1359,Z1359⟩,⟨(R u44 Z2191 44),Z6486,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3041,Z7143,Z3041,Z3041⟩⟩,⟨⟨(R u44 Z580 44),Z5092,(R (R Z7811 u40 40) u64 64),(R u44 Z580 44)⟩,⟨(R u93 Z1489 93),Z5990,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),Z6680,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3314 u120 120),Z7309,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,(R Z7447 u80 80),(R u65 Z66 65)⟩,⟨(R u93 Z1088 93),(R (R Z5252 u15 15) u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1762 u97 97),Z6192,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2604 113),Z6839,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z290,Z3856,Z7568,Z290⟩,⟨(R u56 Z1216 56),(R (R Z5383 u20 20) u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1968,Z6364,Z1968,Z1968⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),Z7003,(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨Z501,Z4989,(R Z7729 u64 64),Z501⟩,⟨Z1392,Z5657,Z1392,Z1392⟩,⟨(R Z2238 u108 108),Z6526,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7197 u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5131,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),(R Z6026 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z6713,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3341,Z7344,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,(R (R (R Z7467 u40 40) u64 64) u80 80),(R u1 Z104 1)⟩,⟨Z1128,(R (R Z5283 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1822,Z6244,Z1822,Z1822⟩,⟨(R u113 Z2713 113),(R Z6861 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3884,Z7618,(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1304 u81 81),Z5436,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6408,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2970 u60 60),Z7063,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z534 u15 15),Z5020,Z7760,(R Z534 u15 15)⟩,⟨Z1414,Z5736,Z1414,Z1414⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z6568 u64 64),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3195,Z7233,Z3195,Z3195⟩⟩,⟨⟨(R Z721 u80 80),Z5176,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1553,Z6068,Z1553,Z1553⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6764 u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3413,(R Z7375 u40 40),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3738,Z7503,(R u8 Z159 8)⟩,⟨Z1154,(R (R Z5321 u20 20) u84 84),Z1154,Z1154⟩,⟨Z1860,(R Z6296 u80 80),Z1860,Z1860⟩,⟨Z2769,Z6896,Z2769,Z2769⟩⟩,⟨⟨(R (R u8 Z379 8) u40 40),(R (R Z4923 u15 15) u79 79),(R Z7652 u40 40),(R (R u8 Z379 8) u40 40)⟩,⟨Z1341,Z5493,Z1341,Z1341⟩,⟨(R u44 Z2151 44),Z6450,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2999,(R (R Z7081 u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z5064 u15 15) u79 79),Z7788,(R Z564 u79 79)⟩,⟨(R u124 Z1458 124),Z5958,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2318 109),(R Z6612 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3255,(R Z7286 u64 64),Z3255,Z3255⟩⟩,⟨⟨Z926,(R (R Z5208 u15 15) u79 79),Z926,Z926⟩,⟨Z1627,Z6108,Z1627,Z1627⟩,⟨(R u49 Z2525 49),(R Z6787 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3496,(R Z7405 u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3582,(R Z7432 u80 80),(R u1 Z38 1)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5234 u15 15) u79 79),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1735 u33 33),Z6162,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2576 49),Z6823,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3826,(R Z7540 u40 40),(R u8 Z250 8)⟩,⟨Z1197,(R (R Z5353 u20 20) u84 84),Z1197,Z1197⟩,⟨(R Z1950 u40 40),(R Z6341 u80 80),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2831,Z6966,Z2831,Z2831⟩⟩,⟨⟨Z485,(R (R Z4950 u20 20) u84 84),Z7691,Z485⟩,⟨Z1368,Z5616,Z1368,Z1368⟩,⟨(R u44 Z2199 44),Z6496,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3080 124),Z7159,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u44 Z584 44),Z5103,Z7835,(R u44 Z584 44)⟩,⟨(R u93 Z1493 93),(R Z5998 u40 40),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),Z6690,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3320,(R Z7319 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R (R Z7453 u40 40) u80 80),(R u65 Z70 65)⟩,⟨Z1101,(R (R Z5259 u15 15) u79 79),Z1101,Z1101⟩,⟨(R Z1789 u33 33),(R Z6202 u40 40),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2614 113),Z6844,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3868,(R Z7577 u64 64),(R Z294 u72 72)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z5401 u20 20) u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1973,(R Z6372 u40 40),Z1973,Z1973⟩,⟨Z2916,(R Z7010 u40 40),Z2916,Z2916⟩⟩,⟨⟨Z505,Z4996,Z7737,Z505⟩,⟨Z1396,Z5678,Z1396,Z1396⟩,⟨(R u44 Z2243 44),Z6534,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7203,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5141,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),Z6038,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),Z6726,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3357,Z7350,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R Z7481 u80 80),(R u65 Z118 65)⟩,⟨Z1135,(R (R Z5296 u15 15) u79 79),Z1135,Z1135⟩,⟨(R u44 Z1832 44),Z6256,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2726 113),Z6875,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4905 u20 20) u84 84),Z7634,(R u8 Z354 8)⟩,⟨Z1311,Z5445,Z1311,Z1311⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6418 u40 40),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z2975 124),(R Z7068 u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z541,Z5040,(R Z7767 u64 64),Z541⟩,⟨(R (R Z1437 u20 20) u60 60),Z5752,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2298 45),Z6580,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3207,Z7242,Z3207,Z3207⟩⟩,⟨⟨(R u8 Z791 8),(R (R (R (R Z5193 u15 15) u20 20) u79 79) u84 84),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u29 Z1564 29),Z6080,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2496 49),Z6768,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3427,(R Z7387 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3758,Z7508,(R (R Z188 u72 72) u84 84)⟩,⟨Z1167,(R (R Z5329 u20 20) u84 84),Z1167,Z1167⟩,⟨(R Z1868 u108 108),(R Z6304 u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2779,Z6911,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4928 u15 15) u79 79),Z7657,(R u65 Z440 65)⟩,⟨Z1345,Z5526,Z1345,Z1345⟩,⟨Z2171,Z6458,Z2171,Z2171⟩,⟨(R Z3022 u60 60),Z7108,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z568,(R (R Z5071 u15 15) u79 79),(R Z7793 u64 64),Z568⟩,⟨(R u29 Z1471 29),Z5966,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2322 109),(R Z6624 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3261,(R Z7295 u80 80),Z3261,Z3261⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5212 u15 15) u79 79),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1631 u64 64),Z6118,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2529 49),(R (R Z6792 u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3505,(R Z7413 u80 80),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40922 ok40922)
