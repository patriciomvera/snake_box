import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s19818 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109963377180726) (lf 57349) (lf 57349)) (node (lf 130303739125925) (lf 1130537660177088582) (lf 130303739125925) (lf 130303739125925)) (lf 112713566560397) (lf 16577880247)) (node (node (lf 42334217805837) (lf 7896161312436369653788) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740197) (lf 8781388851895389683734) (lf 101716973740197) (lf 101716973740197)) (lf 999917328870719638) (lf 3162371)) (node (node (lf 84023517438318590189256710) (lf 9372081002112122585152) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 417835) (lf 9445795906519405789222) (lf 417835) (lf 417835)) (lf 17114587295) (lf 3211591)) (node (node (lf 4362330141) (lf 1130504671606538262) (lf 4362330141) (lf 4362330141)) (lf 9445602264933595545776) (lf 7449976939) (lf 85772107743256))) (node (node (node (lf 4630683653) (lf 139651399532616) (lf 4630683653) (lf 4630683653)) (node (lf 26941189316623) (lf 1153059509154873452) (lf 26941189316623) (lf 26941189316623)) (lf 12322848423588385046542) (lf 16443580601)) (node (node (lf 9961448981879698046982) (lf 7084369475098456277038) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1499191) (lf 7674638258362913259556) (lf 1499191) (lf 1499191)) (lf 1549291054145536024) (lf 3244303)) (node (node (lf 118208171532423) (lf 9371909876321398472788) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389140541) (lf 8707800052675719594040) (lf 8389140541) (lf 8389140541)) (lf 1925351) (lf 3227993)) (node (node (lf 125906229502117) (lf 936838887815544859) (lf 125906229502117) (lf 125906229502117)) (lf 1026932878649892996) (lf 1135037413930598572) (lf 98966515908636))) (node (node (node (lf 4764917767) (lf 7379400274593406222360) (lf 4764917767) (lf 4764917767)) (node (lf 131403384938639) (lf 6051198666989325418510) (lf 131403384938639) (lf 131403384938639)) (lf 14295916691) (lf 114852675792889672658288700)) (node (node (lf 46731190542357) (lf 7822320306140008218676) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418983) (lf 8781532974780047196196) (lf 135801968418983) (lf 135801968418983)) (lf 6510321741) (lf 3211559)) (node (node (lf 10268893333) (lf 1130531059214909452) (lf 10268893333) (lf 10268893333)) (lf 16980091037) (lf 16443613413) (lf 3228009)) (node (node (lf 3288653861) (lf 1130537658029604902) (lf 3288653861) (lf 3288653861)) (lf 7047028807) (lf 16577896691) (lf 112160789856286))) (node (node (node (lf 109961364422788) (lf 8265060162915189489688) (lf 109961364422788) (lf 109961364422788)) (node (lf 1466419) (lf 8560181040999756775438) (lf 1466419) (lf 1466419)) (lf 1098995421161226388) (lf 9408965512754617893054)) (node (node (lf 117108257235077) (lf 116560447045686) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558553) (lf 8781695104366632828964) (lf 35737953558553) (lf 35737953558553)) (lf 14832738461) (lf 3359035)) (node (node (lf 103914386137229) (lf 1130485979774369812) (lf 103914386137229) (lf 103914386137229)) (lf 17114341567) (lf 6912794663) (lf 3187075)) (node (node (lf 15771984011) (lf 1130534360702631992) (lf 15771984011) (lf 15771984011)) (lf 630859) (lf 16980549861) (lf 105564793733166)))) (node (node (node (node (lf 155659) (lf 138550679928886) (lf 155659) (lf 155659)) (node (lf 103915728511117) (lf 1130533262801600592) (lf 103915728511117) (lf 103915728511117)) (lf 121509793800333) (lf 16577781975)) (node (node (lf 112710479093899) (lf 105563719991326) (lf 112710479093899) (lf 112710479093899)) (node (lf 103916265447573) (lf 7674737329858134196246) (lf 103916265447573) (lf 103916265447573)) (lf 9076798001593970114710) (lf 3260675)) (node (node (lf 87421443301523) (lf 8265105225299742343240) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548459) (lf 7674737344151785357360) (lf 1548459) (lf 1548459)) (lf 1056865) (lf 3490125)) (node (node (lf 6510092319) (lf 1130531059885998102) (lf 6510092319) (lf 6510092319)) (lf 1153027620096901296) (lf 16040943787) (lf 98966247473176))) (node (node (node (lf 1613957) (lf 138552156323916) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122169894) (lf 1153059509691744372) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6510223437) (lf 135256306679992)) (node (node (lf 86871016292486) (lf 7527136368864564609070) (lf 86871016292486) (lf 86871016292486)) (node (lf 30239992635415) (lf 7231952429390097743908) (lf 30239992635415) (lf 30239992635415)) (lf 104576584825608356753915930) (lf 3162391)) (node (node (lf 7896026205551489900690) (lf 139652339056726) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094009373) (lf 9003074058645175894072) (lf 4094009373) (lf 4094009373)) (lf 1876069) (lf 3359067)) (node (node (lf 125356406513796) (lf 1130531060825522212) (lf 125356406513796) (lf 125356406513796)) (lf 5839069255) (lf 1135037413527748780) (lf 112160655638556))) (node (node (node (lf 1368199) (lf 8264925054926368129048) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715651726) (lf 6789140487533087719438) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1744981) (lf 9445872513900345131228)) (node (node (lf 83418980840616371656237074) (lf 112162266251316) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 135801968320663) (lf 8560181053094384680996) (lf 135801968320663) (lf 135801968320663)) (lf 8389369941) (lf 3391789)) (node (node (lf 101165338640532) (lf 1130485979371716622) (lf 101165338640532) (lf 101165338640532)) (lf 4362592303) (lf 16443547813) (lf 3244397)) (node (node (lf 7046832167) (lf 1130511270421233712) (lf 7046832167) (lf 7046832167)) (lf 7047094345) (lf 16577880243) (lf 138549069316126))) (node (node (node (lf 1006739467) (lf 123155503644696) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 7674584206371291693076) (lf 16308936883) (lf 16308936883)) (lf 5839151127) (lf 70927023611969)) (node (node (lf 117110136348821) (lf 9298059838636526469184) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543129) (lf 6789194543922755797030) (lf 4362543129) (lf 4362543129)) (lf 8523620447) (lf 3522875)) (node (node (lf 990895282651873420) (lf 1130504671472320532) (lf 990895282651873420) (lf 990895282651873420)) (lf 12819226783) (lf 15638257831) (lf 3416479)) (node (node (lf 59926672416811) (lf 1130512371275055172) (lf 59926672416811) (lf 59926672416811)) (lf 128656552321162) (lf 16443547829) (lf 1425454)))) (node (node (node (node (lf 1204357) (lf 116561118134336) (lf 1204357) (lf 1204357)) (node (lf 130304812884109) (lf 1153059507275825232) (lf 130304812884109) (lf 130304812884109)) (lf 8707800064226900869260) (lf 17249001717)) (node (node (lf 774704907278172292) (lf 7822230229749414133804) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702859460773) (lf 6789149506826970382372) (lf 134702859460773) (lf 134702859460773)) (lf 6510272585) (lf 3350935)) (node (node (lf 100615985504407) (lf 8265096220299510841420) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056383) (lf 9003074054247129382960) (lf 2056383) (lf 2056383)) (lf 140752589668560) (lf 3539279)) (node (node (lf 6510092313) (lf 1130538756467507222) (lf 6510092313) (lf 6510092313)) (lf 11953940561512800755716) (lf 68726792429645) (lf 116558433779736))) (node (node (node (lf 11074183301) (lf 139652204838996) (lf 11074183301) (lf 11074183301)) (node (lf 97318524510375) (lf 7305649320498383061004) (lf 97318524510375) (lf 97318524510375)) (lf 14027423944) (lf 1040507)) (node (node (lf 1204243) (lf 116559910174766) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 8707691955289546227748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 2056413) (lf 3375389)) (node (node (lf 1253401) (lf 1130481581190922252) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 9445795923012080205892) (lf 12953559213) (lf 12953559213)) (lf 7852630117) (lf 3539291)) (node (node (lf 56628540203047) (lf 1130500274633703462) (lf 56628540203047) (lf 56628540203047)) (lf 1035945575462789254) (lf 140203773452463) (lf 1277980))) (node (node (node (lf 13355835527) (lf 100065759117336) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622125) (lf 8560027918612425900046) (lf 35737416622125) (lf 35737416622125)) (lf 64327135043605) (lf 2089087)) (node (node (lf 99516071190675) (lf 123157382692916) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076626847213796245654) (lf 9076689887159191650340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101305045) (lf 3375413)) (node (node (lf 1302683) (lf 1130504671069667342) (lf 1302683) (lf 1302683)) (lf 4228309023) (lf 7449944167) (lf 3195253)) (node (node (lf 7046897701) (lf 1130534360165761072) (lf 7046897701) (lf 7046897701)) (lf 128107132035271) (lf 68727329169461) (lf 105564659515436))) (node (node (node (lf 11476770955) (lf 7822230220953321111580) (lf 11476770955) (lf 11476770955)) (node (lf 1089971177462849682) (lf 9445480644649884631060) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 7986667543) (lf 17249067233)) (node (node (lf 7822230220957885309074) (lf 8265096213702441074752) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526455) (lf 8707691956389057855526) (lf 12953526455) (lf 12953526455)) (lf 1040479) (lf 3522881)) (node (node (lf 86441664369572064459407374) (lf 1130531059751780372) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1581121) (lf 16577781959) (lf 3539325)) (node (node (lf 59926672416781) (lf 1130534361507938372) (lf 59926672416781) (lf 59926672416781)) (lf 59928551710733) (lf 2023543) (lf 105565196386356)))) (node (node (node (node (lf 80273610948740) (lf 139650862661696) (lf 80273610948740) (lf 80273610948740)) (node (lf 8707709976289488486540) (lf 1130538761970434152) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 7449747527) (lf 17249001657)) (node (node (lf 7527046286980775231620) (lf 109962706092076) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424759956) (lf 8707610890496253411364) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6510256153) (lf 3547567)) (node (node (lf 118209782161559) (lf 117661435084876) (lf 118209782161559) (lf 118209782161559)) (node (lf 9224227824150015983770) (lf 9445615772429915291704) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1594336947366314084) (lf 3490133)) (node (node (lf 1351717) (lf 1130504672546062372) (lf 1351717) (lf 1351717)) (lf 117111478853765) (lf 139104127639757) (lf 139648178307096))) (node (node (node (lf 1543626759) (lf 2064508) (lf 1543626759) (lf 1543626759)) (node (lf 131403519221927) (lf 8707691942095406694412) (lf 131403519221927) (lf 131403519221927)) (lf 5839167571) (lf 2056427)) (node (node (lf 12013723795) (lf 7896026217641687826484) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 7305793448880598712356) (lf 101717107859607) (lf 101717107859607)) (lf 1728715) (lf 3490079)) (node (node (lf 3825410071) (lf 1130504670935449612) (lf 3825410071) (lf 3825410071)) (node (lf 12685058205) (lf 9445840965605423759440) (lf 12685058205) (lf 12685058205)) (lf 15906709733) (lf 3195235)) (node (node (lf 100067236438150) (lf 1130517866820010022) (lf 100067236438150) (lf 100067236438150)) (lf 4899528773) (lf 139654017663150) (lf 95668115193886))) (node (node (node (lf 13490135175) (lf 105563317338136) (lf 13490135175) (lf 13490135175)) (node (lf 11879694508) (lf 7674638246268285353998) (lf 11879694508) (lf 11879694508)) (lf 134704470204565) (lf 115457138711704186097745982)) (node (node (lf 86321931657349) (lf 105565330604086) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558581) (lf 9002947946860493013028) (lf 35737953558581) (lf 35737953558581)) (lf 14832804045) (lf 3359031)) (node (node (lf 1946329101) (lf 1130531059349127182) (lf 1946329101) (lf 1946329101)) (lf 8523341855) (lf 7986864231) (lf 3252619)) (node (node (lf 11611234443) (lf 1130512370469748792) (lf 11611234443) (lf 11611234443)) (lf 14027399365) (lf 13724936101521842143284) (lf 138550008840236))) (node (node (node (lf 7453250302387237781643) (lf 105563585773596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 9076843000750429503508) (lf 64325255864341) (lf 64325255864341)) (lf 135804116164807) (lf 17249050817)) (node (node (lf 1237015) (lf 123158187999296) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 8707800042780114944038) (lf 12416622745) (lf 12416622745)) (lf 17114603743) (lf 3227973)) (node (node (lf 999903581552459926) (lf 1153059503249293332) (lf 999903581552459926) (lf 999903581552459926)) (lf 96718788228421268288241712) (lf 1621353597059760200) (lf 3441023)) (node (node (lf 90673421238057828838834188) (lf 1130517868967493702) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 59928551661581) (lf 13798732086116386390102) (lf 1474612))))) (node (node (node (node (node (lf 90117) (lf 116560447045686) (lf 90117) (lf 90117)) (node (lf 130303739125901) (lf 1130538759688732742) (lf 130303739125901) (lf 130303739125901)) (lf 130306155323589) (lf 17114783975)) (node (node (lf 9887797112474035109892) (lf 117658213859356) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 101716973740181) (lf 9076536757075279380502) (lf 101716973740181) (lf 101716973740181)) (lf 1108007568553951382) (lf 3187075)) (node (node (lf 84023517546408279848181778) (lf 112163608428616) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 94905178124558540946620442) (lf 9076870032243798425638) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1843297) (lf 3260743)) (node (node (lf 6509813789) (lf 1130511268676403222) (lf 6509813789) (lf 6509813789)) (lf 1153027620231151800) (lf 16040960235) (lf 86871619387416))) (node (node (node (lf 1155205) (lf 116561923440716) (lf 1155205) (lf 1155205)) (node (lf 61026184060967) (lf 1130537662861443182) (lf 61026184060967) (lf 61026184060967)) (lf 12322920488879407054862) (lf 17248886969)) (node (node (lf 96217938911371) (lf 7822239238048180518958) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772698647) (lf 8560081973902582349860) (lf 31339772698647) (lf 31339772698647)) (lf 1549291054011318296) (lf 3195157)) (node (node (lf 118209782210711) (lf 123159530176596) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 9002947957855609290808) (lf 4094074925) (lf 4094074925)) (lf 1990887) (lf 3277145)) (node (node (lf 98967590576260) (lf 936838892849070116) (lf 98967590576260) (lf 98967590576260)) (lf 1026937276696404100) (lf 1067481769849749676) (lf 100066027552796))) (node (node (node (lf 4765048839) (lf 7895918115857467949080) (lf 4765048839) (lf 4765048839)) (node (lf 7010555477762724118670) (lf 6051207674188580175886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 16309215443) (lf 114852675792889672121417788)) (node (node (lf 46732801155093) (lf 8265042163909842763828) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968418967) (lf 9002893903664964468772) (lf 135801968418967) (lf 135801968418967)) (lf 8389402717) (lf 3227943)) (node (node (lf 101715094462613) (lf 1130533258238197772) (lf 101715094462613) (lf 101715094462613)) (lf 9298023808193998979228) (lf 15906676933) (lf 3260777)) (node (node (lf 3825524773) (lf 1130538757541249062) (lf 3825524773) (lf 3825524773)) (lf 5436416069) (lf 16443662547) (lf 116558836432926))) (node (node (node (lf 13423018118) (lf 116558433779736) (lf 13423018118) (lf 13423018118)) (node (lf 3691421747) (lf 8560226076996030562318) (lf 3691421747) (lf 3691421747)) (lf 9003002017000365523092) (lf 2105473)) (node (node (lf 117110136316053) (lf 117659958689846) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655833) (lf 9003074047650059616292) (lf 3825655833) (lf 3825655833)) (lf 16980353181) (lf 3391803)) (node (node (lf 846763051944411276) (lf 1130493676355878932) (lf 846763051944411276) (lf 846763051944411276)) (lf 12819292335) (lf 16040927463) (lf 3219847)) (node (node (lf 1053937981860438154) (lf 1130537659237564472) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 15772262603) (lf 16980549845) (lf 109962840309806)))) (node (node (node (node (lf 1161938600137375748) (lf 139650191573046) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 130304007577741) (lf 1130534362313244752) (lf 130304007577741) (lf 130304007577741)) (lf 130305886822541) (lf 16577781943)) (node (node (lf 95118293049477) (lf 9298023791147809767454) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973625493) (lf 8560181045397803286550) (lf 101716973625493) (lf 101716973625493)) (lf 6510272597) (lf 3285391)) (node (node (lf 100615582834835) (lf 117661166649416) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056381) (lf 8707800048277673082928) (lf 2056381) (lf 2056381)) (lf 141302345490641) (lf 3359055)) (node (node (lf 4362313753) (lf 1130533258909286422) (lf 4362313753) (lf 4362313753)) (lf 46734412161093) (lf 9224444023324234301610) (lf 100065759117336))) (node (node (node (lf 10000375941) (lf 139651667968076) (lf 10000375941) (lf 10000375941)) (node (lf 91277957880799342247591950) (lf 1153059509825962102) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 6510223433) (lf 140753999036600)) (node (node (lf 95667109314694) (lf 7822284274044454305838) (lf 95667109314694) (lf 95667109314694)) (node (lf 34638307581975) (lf 7305739405685070168100) (lf 34638307581975) (lf 34638307581975)) (lf 1827037) (lf 3227927)) (node (node (lf 7896026202252887867526) (lf 138553498501216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107757) (lf 9445795916415010439224) (lf 8389107757) (lf 8389107757)) (lf 7315726437) (lf 3391835)) (node (node (lf 1026919682631049348) (lf 1130533259848810532) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 12027736550504451858438) (lf 1957999) (lf 116558702215196))) (node (node (node (lf 1630343) (lf 7379508360984463310872) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715618958) (lf 7231862345302922264590) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 7852433477) (lf 9445872513900345131196)) (node (node (lf 83418980840614172431630340) (lf 7896161325630509187124) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 8707755005684329529380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6241820701) (lf 3457325)) (node (node (lf 237595) (lf 738675560569667598) (lf 237595) (lf 237595)) (lf 4362592287) (lf 15369543845) (lf 3309933)) (node (node (lf 7046897703) (lf 1130512369932877872) (lf 7046897703) (lf 7046897703)) (lf 114912455614661) (lf 9224480056519836713138) (lf 139648580960286))) (node (node (node (lf 2885804043) (lf 139648178307096) (lf 2885804043) (lf 2885804043)) (node (lf 12282388627) (lf 8707601874500905631764) (lf 12282388627) (lf 12282388627)) (lf 6376054807) (lf 70926889394241)) (node (node (lf 117110136283269) (lf 112163071557696) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107974297) (lf 7674638259462424887334) (lf 101717107974297) (lf 101717107974297)) (lf 778327) (lf 3350935)) (node (node (lf 8117414155484147122316) (lf 1130511268542185492) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 17114325167) (lf 16577847527) (lf 3441021)) (node (node (lf 59926403964965) (lf 1130517868833275972) (lf 59926403964965) (lf 59926403964965)) (lf 1679437) (lf 16443416757) (lf 138550143057966)))) (node (node (node (node (lf 1138823) (lf 117660629778496) (lf 1138823) (lf 1138823)) (node (lf 6936768500368374268044) (lf 1130533264412213352) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8707854109071898132620) (lf 16577896681)) (node (node (lf 918820095354028164) (lf 98967589650476) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702322458773) (lf 7305658340891777351716) (lf 134702322458773) (lf 134702322458773)) (lf 6510272537) (lf 3449251)) (node (node (lf 118208171548823) (lf 116561923440716) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466539) (lf 9445804919216218685488) (lf 1466539) (lf 1466539)) (lf 140752589652176) (lf 3244369)) (node (node (lf 1297089471254331416) (lf 1153059503383511062) (lf 1297089471254331416) (lf 1297089471254331416)) (lf 11953940565910847266820) (lf 68726792233005) (lf 123155503644696))) (node (node (node (lf 13221666949) (lf 123159664394326) (lf 13221666949) (lf 13221666949)) (node (lf 97318524510351) (lf 7674584201973245181964) (lf 97318524510351) (lf 97318524510351)) (lf 15034097868) (lf 2072827)) (node (node (lf 1543675923) (lf 9371900848231422787630) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 8781478931584518651940) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1827027) (lf 3490077)) (node (node (lf 1677910037) (lf 1130484879725854732) (lf 1677910037) (lf 1677910037)) (node (lf 12953559197) (lf 9445669823322025230406) (lf 12953559197) (lf 12953559197)) (lf 7315693637) (lf 3318163)) (node (node (lf 10847144912193109417990) (lf 1130504672680280102) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 126458200121478) (lf 139654017663206) (lf 138548935098396))) (node (node (node (lf 11208417415) (lf 7822284261949826400280) (lf 11208417415) (lf 11208417415)) (node (lf 4362477615) (lf 8781388847497343172622) (lf 4362477615) (lf 4362477615)) (lf 102762974726246480931749908) (lf 70927023792239)) (node (node (lf 117108257235091) (lf 138550545711156) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651826838) (lf 9445624768634053771300) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101305037) (lf 3391797)) (node (node (lf 1269907) (lf 1130511268139532302) (lf 1269907) (lf 1269907)) (lf 8523341879) (lf 7986815079) (lf 3309941)) (node (node (lf 7046897713) (lf 1130537658700693552) (lf 7046897713) (lf 7046897713)) (lf 14027399367) (lf 13724936101522781798484) (lf 109962706092076))) (node (node (node (lf 13624254603) (lf 8264952078723155656732) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 8707655917696434176020) (lf 1482805) (lf 1482805)) (lf 65426781003799) (lf 17249067201)) (node (node (lf 7822230218758660702340) (lf 116561118134336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639129) (lf 9002893904764476096550) (lf 12416639129) (lf 12416639129)) (lf 778271) (lf 3547567)) (node (node (lf 105014031999119) (lf 1130533258775068692) (lf 105014031999119) (lf 105014031999119)) (lf 4362543153) (lf 16577781927) (lf 3359103)) (node (node (lf 59926403915789) (lf 1130537660042870852) (lf 59926403915789) (lf 59926403915789)) (lf 59928820162629) (lf 69826975260727) (lf 112162266251316)))) (node (node (node (node (lf 1089541) (lf 117661166649416) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 1153059508886437992) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 5436399631) (lf 16577798329)) (node (node (lf 918828892453707908) (lf 112161729380396) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002839869819446395028) (lf 8781397866791225835556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 5704851481) (lf 3195149)) (node (node (lf 100615985488019) (lf 123158993305676) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548349) (lf 8707755016679445807160) (lf 1548349) (lf 1548349)) (lf 1892581) (lf 3424599)) (node (node (lf 3557138469) (lf 1130511269615927332) (lf 3557138469) (lf 3557138469)) (lf 125908377247941) (lf 139104127590605) (lf 86871887822876))) (node (node (node (lf 2617368583) (lf 2080894) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221903) (lf 9002839847275296391180) (lf 131403519221903) (lf 131403519221903)) (lf 5704933395) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 8264961099116549947444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 7674728330355460833316) (lf 135802102669479) (lf 135802102669479)) (lf 2056403) (lf 3522847)) (node (node (lf 204821) (lf 1130511268005314572) (lf 204821) (lf 204821)) (lf 16980091061) (lf 16443580645) (lf 3309923)) (node (node (lf 126455515504774) (lf 1130531060959739942) (lf 126455515504774) (lf 126455515504774)) (lf 57729259987013) (lf 139654017630382) (lf 98966650126366))) (node (node (node (lf 13490135173) (lf 7822320290746845429784) (lf 13490135173) (lf 13490135173)) (node (lf 105564995961004) (lf 8707655914397899292686) (lf 105564995961004) (lf 105564995961004)) (lf 1098999269653364932) (lf 115457101795695841518534718)) (node (node (lf 99516339658901) (lf 9298023804341949300790) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655861) (lf 9076734923155465437220) (lf 3825655861) (lf 3825655861)) (lf 16980353237) (lf 3408183)) (node (node (lf 4093878293) (lf 1130533258372415502) (lf 4093878293) (lf 4093878293)) (lf 12953575607) (lf 7449927751) (lf 3277175)) (node (node (lf 15772000427) (lf 1130517868027969592) (lf 15772000427) (lf 15772000427)) (lf 15638012101) (lf 16443662549) (lf 139649520484396))) (node (node (node (lf 1155085) (lf 7896107269240841109532) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 9003074038853966594068) (lf 64324987297813) (lf 64324987297813)) (lf 135804653068487) (lf 141304224555201)) (node (node (lf 47832447000599) (lf 9298167925027583557696) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526425) (lf 8707908129171172032550) (lf 12953526425) (lf 12953526425)) (lf 15101321375) (lf 3260741)) (node (node (lf 999903581552459918) (lf 1130493676490096662) (lf 999903581552459918) (lf 999903581552459918)) (lf 141300197728433) (lf 15638257865) (lf 3473791)) (node (node (lf 90673421238059478307602444) (lf 1130531063107223622) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 100344827939109294114947084) (lf 13798700558169410289718) (lf 138550545711156))))) (node (node (node (node (node (lf 155653) (lf 117659958689846) (lf 155653) (lf 155653)) (node (lf 97318390243469) (lf 1153059506604736582) (lf 97318390243469) (lf 97318390243469)) (lf 114912724033677) (lf 17114783959)) (node (node (lf 9887797121270128132100) (lf 100066161770526) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 99517816152213) (lf 7674638250666331865110) (lf 99517816152213) (lf 99517816152213)) (lf 1108003719927611542) (lf 3195139)) (node (node (lf 84023517546404981246148614) (lf 7896161336625625464904) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564861) (lf 8560118009296671146032) (lf 1564861) (lf 1564861)) (lf 8657838161) (lf 3293511)) (node (node (lf 4362330137) (lf 1130512368188047382) (lf 4362330137) (lf 4362330137)) (lf 1153027620231151792) (lf 15906726059) (lf 94568200896536))) (node (node (node (lf 1220741) (lf 123158993305676) (lf 1220741) (lf 1220741)) (node (lf 61026184060943) (lf 1130538762373087342) (lf 61026184060943) (lf 61026184060943)) (lf 12322920488879407022094) (lf 140753999134952)) (node (node (lf 96217938911367) (lf 7896026214343152943150) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508519) (lf 8707655926492527198244) (lf 65424767508519) (lf 65424767508519)) (lf 761939) (lf 3277077)) (node (node (lf 6715326495144419672198) (lf 139652204838996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074909) (lf 9445669815625443835960) (lf 4094074909) (lf 4094074909)) (lf 1990891) (lf 3293529)) (node (node (lf 125356406571173) (lf 936838890701586468) (lf 125356406571173) (lf 125356406571173)) (lf 1026937276964839556) (lf 1135037413930401964) (lf 105563585773596))) (node (node (node (lf 1171591) (lf 8264852997332330070040) (lf 1171591) (lf 1171591)) (node (lf 8781505959783715651750) (lf 6125057700878335901710) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14430134419) (lf 114852565098911132447113276)) (node (node (lf 46732801187861) (lf 109963242962996) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 9445615761434799013924) (lf 105015642742935) (lf 105015642742935)) (lf 6510321693) (lf 3260711)) (node (node (lf 12416393367) (lf 1130537656284774412) (lf 12416393367) (lf 12416393367)) (lf 1564735) (lf 15906676901) (lf 3309929)) (node (node (lf 7046750245) (lf 1153059504457252902) (lf 7046750245) (lf 7046750245)) (lf 57729796874309) (lf 16443662515) (lf 123155906297886))) (node (node (node (lf 13423018116) (lf 8265105198911463276568) (lf 13423018116) (lf 13423018116)) (node (lf 12282405043) (lf 6789140490831622602772) (lf 12282405043) (lf 12282405043)) (lf 1098999269653250196) (lf 70927023841377)) (node (node (lf 99516339626117) (lf 123157516910646) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543157) (lf 9445795905419894161444) (lf 4362543157) (lf 4362543157)) (lf 1826911) (lf 3473723)) (node (node (lf 990878240020267148) (lf 1130494775867523092) (lf 990878240020267148) (lf 990878240020267148)) (lf 12819292319) (lf 16577798375) (lf 3375485)) (node (node (lf 1417261) (lf 1130538758749208632) (lf 1417261) (lf 1417261)) (lf 13758980235) (lf 16980549813) (lf 112161863598126)))) (node (node (node (node (lf 1106053) (lf 109964048269376) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 1130537660848177232) (lf 103915460010125) (lf 103915460010125)) (lf 8707854109071898132676) (lf 16577650871)) (node (node (lf 112710479093893) (lf 117658348077086) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025317) (lf 8560226081394077073430) (lf 134702591025317) (lf 134702591025317)) (lf 5839167561) (lf 3293443)) (node (node (lf 118207768879251) (lf 123158724870216) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 8781587024572645507120) (lf 1564851) (lf 1564851)) (lf 123709958095056) (lf 3408207)) (node (node (lf 6509797401) (lf 1130534358420930582) (lf 6509797401) (lf 6509797401)) (lf 11953940565911115726917) (lf 1941613) (lf 105563317338136))) (node (node (node (lf 11074117765) (lf 1736788) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943850287122169870) (lf 6051171644292049518604) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1513262256791060552) (lf 140753864818872)) (node (node (lf 95668115988618) (lf 109962840309806) (lf 95668115988618) (lf 95668115988618)) (node (lf 65424633159703) (lf 7674674287159932289060) (lf 65424633159703) (lf 65424633159703)) (lf 1810643) (lf 3277079)) (node (node (lf 7896026205551489900678) (lf 139653010145376) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389107741) (lf 9445831945212029468728) (lf 8389107741) (lf 8389107741)) (lf 7852597349) (lf 3473755)) (node (node (lf 3691372583) (lf 1130537657895387172) (lf 3691372583) (lf 3691372583)) (lf 117661167575174) (lf 8523735087) (lf 117658213859356))) (node (node (node (lf 10134610055) (lf 7822230218754297856024) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 7305649321597894688782) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 5704818709) (lf 9445872513900345000124)) (node (node (lf 83418980840616371656237060) (lf 116560312827956) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076653869361651925158) (lf 8781541981979301953572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389369933) (lf 3359023)) (node (node (lf 253979) (lf 1130494775464869902) (lf 253979) (lf 253979)) (lf 8523358271) (lf 9003074085041038983332) (lf 3285391)) (node (node (lf 3825606693) (lf 1130517867491098672) (lf 3825606693) (lf 3825606693)) (lf 128106595147973) (lf 2007157) (lf 98967589650476))) (node (node (node (lf 5033287691) (lf 6641602571436743295004) (lf 5033287691) (lf 5033287691)) (node (lf 16308953267) (lf 8781388850795878055956) (lf 16308953267) (lf 16308953267)) (lf 7986667591) (lf 17249067261)) (node (node (lf 6641530511650192507012) (lf 9371864829330008408128) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639157) (lf 8560081975002093977638) (lf 12416639157) (lf 12416639157)) (lf 8523604055) (lf 3375425)) (node (node (lf 1302559) (lf 1130512368053829652) (lf 1302559) (lf 1302559)) (lf 17114325151) (lf 16040911047) (lf 3473789)) (node (node (lf 26941055082509) (lf 1130531062973005892) (lf 26941055082509) (lf 26941055082509)) (lf 59928551710789) (lf 139104664461525) (lf 139649654702126)))) (node (node (node (node (lf 1204359) (lf 1572928) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486564) (lf 1130534363923857512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8707854107422429315212) (lf 16577896633)) (node (node (lf 918828891447050372) (lf 105564659515436) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6936804533563976614036) (lf 7674593222366639472676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 5839069209) (lf 3482023)) (node (node (lf 100615582834823) (lf 9298113888429124780108) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056371) (lf 8707746009480191049784) (lf 2056371) (lf 2056371)) (lf 942181) (lf 3391829)) (node (node (lf 1297089473536049176) (lf 1130494776941264932) (lf 1297089473536049176) (lf 1297089473536049176)) (lf 117111747322053) (lf 13429788191944845590604) (lf 1245208))) (node (node (node (lf 13221798021) (lf 1753174) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221931) (lf 8707601870102859120652) (lf 131403519221931) (lf 131403519221931)) (lf 15034097864) (lf 2089211)) (node (node (lf 10134659219) (lf 139649654702126) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 9002839860469435924516) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1827019) (lf 3522845)) (node (node (lf 3825410071) (lf 1130494775330652172) (lf 3825410071) (lf 3825410071)) (node (lf 16980123837) (lf 9445795929609149972560) (lf 16980123837) (lf 16980123837)) (lf 7852564549) (lf 3514795)) (node (node (lf 100617059360903) (lf 1130511269750145062) (lf 100617059360903) (lf 100617059360903)) (lf 1646665) (lf 1144045712696983726) (lf 139648446742556))) (node (node (node (lf 13355901063) (lf 7896071238244798824472) (lf 13355901063) (lf 13355901063)) (node (lf 4362477613) (lf 9002749776382260445198) (lf 4362477613) (lf 4362477613)) (lf 134704470319301) (lf 115457138711704186634747998)) (node (node (lf 99516339626131) (lf 139650057355316) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 8560226089090658467876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16980386013) (lf 3424565)) (node (node (lf 1269899) (lf 1130512367651176462) (lf 1269899) (lf 1269899)) (lf 4228243487) (lf 7047274567) (lf 3162487)) (node (node (lf 3154485291) (lf 1130538758212337712) (lf 3154485291) (lf 3154485291)) (lf 15638012103) (lf 13724936101522781667380) (lf 116559775957036))) (node (node (node (lf 11476787339) (lf 98966515908636) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 8707691946493453205524) (lf 31339638464533) (lf 31339638464533)) (lf 65426780905495) (lf 141304358772929)) (node (node (lf 7822230220957683957892) (lf 8265105220901695832128) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288703129) (lf 9002902911963730853926) (lf 106115288703129) (lf 106115288703129)) (lf 8523603999) (lf 3178821)) (node (node (lf 855771350710796430) (lf 1130534358286712852) (lf 855771350710796430) (lf 855771350710796430)) (lf 8657575993) (lf 15503777959) (lf 3383707)) (node (node (lf 90673421184014633310388236) (lf 1130538759554515012) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 44535388872717) (lf 69826975162423) (lf 116560312827956)))) (node (node (node (node (lf 1409392645) (lf 123158724870216) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488437388) (lf 1130534364192292972) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 7449747471) (lf 17248985321)) (node (node (lf 1171471) (lf 116559775957036) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 6789194542823244169252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1549291054145634376) (lf 3244301)) (node (node (lf 118208171532435) (lf 139651667968076) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575925) (lf 9002902921859335503928) (lf 4362575925) (lf 4362575925)) (lf 1925349) (lf 3178841)) (node (node (lf 3557072901) (lf 891802896575283236) (lf 3557072901) (lf 3557072901)) (lf 117111747289221) (lf 139104127590573) (lf 94568469331996))) (node (node (node (lf 4764852231) (lf 139654889193596) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971431) (lf 9445561705045130936332) (lf 131403384971431) (lf 131403384971431)) (lf 14430150867) (lf 70926889558125)) (node (node (lf 1220629) (lf 100067638165556) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 8560172045895129923620) (lf 135802102669463) (lf 135802102669463)) (lf 2056395) (lf 3211553)) (node (node (lf 3825410069) (lf 1130512367516958732) (lf 3825410069) (lf 3825410069)) (lf 12684992669) (lf 15638241477) (lf 3178857)) (node (node (lf 126456052375686) (lf 1130533259983028262) (lf 126456052375686) (lf 126456052375686)) (lf 5436416071) (lf 1990771) (lf 105563719991326))) (node (node (node (lf 10201645188) (lf 7896107267041817853976) (lf 10201645188) (lf 10201645188)) (node (lf 12886352046) (lf 8781442890692871716878) (lf 12886352046) (lf 12886352046)) (lf 990909030104334484) (lf 9445881521099733975230)) (node (node (lf 117108525703317) (lf 109963377180726) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772813337) (lf 9445669804630327558180) (lf 31339772813337) (lf 31339772813337)) (lf 14832803997) (lf 3424567)) (node (node (lf 6241361941) (lf 1130534357884059662) (lf 6241361941) (lf 6241361941)) (lf 12953575599) (lf 7986798663) (lf 3309943)) (node (node (lf 11745452171) (lf 1130531062167699512) (lf 11745452171) (lf 11745452171)) (lf 15638077641) (lf 16443662517) (lf 98967723868206))) (node (node (node (lf 42333143932939) (lf 109961632350236) (lf 42333143932939) (lf 42333143932939)) (node (lf 93091568025198314593337380) (lf 7305649325995941199894) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 135804116066455) (lf 17248821441)) (node (node (lf 47832447049751) (lf 138551351017536) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 8781695105466144456742) (lf 499755) (lf 499755)) (lf 17114587351) (lf 3293509)) (node (node (lf 8191210140077751713934) (lf 1130494776001740822) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 141300197695665) (lf 15638241481) (lf 3506559)) (node (node (lf 97318390292621) (lf 1130533262130511942) (lf 97318390292621) (lf 97318390292621)) (lf 114912724082885) (lf 17114783987) (lf 139650057355316))))) (node (node (node (node (node (lf 155655) (lf 1490998) (lf 155655) (lf 155655)) (node (lf 130304007577765) (lf 1130531063778312272) (lf 130304007577765) (lf 130304007577765)) (lf 130306155323533) (lf 17114783927)) (node (node (lf 95118293049483) (lf 9371765731446508404766) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322573461) (lf 8707655918795945803798) (lf 134702322573461) (lf 134702322573461)) (lf 1108007568553853078) (lf 3219847)) (node (node (lf 84023517546408279848181766) (lf 116561655005256) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548467) (lf 8707691961886615994416) (lf 1548467) (lf 1548467)) (lf 794705) (lf 3457357)) (node (node (lf 6509813785) (lf 1130517865746268182) (lf 6509813785) (lf 6509813785)) (lf 1153027620231119024) (lf 16040943819) (lf 95667712540696))) (node (node (node (lf 1351813) (lf 1671244) (lf 1351813) (lf 1351813)) (node (lf 61026049777679) (lf 1130538762775740532) (lf 61026049777679) (lf 61026049777679)) (lf 1712209) (lf 140753999134904)) (node (node (lf 783713206178758790) (lf 100067235512366) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508503) (lf 8781442902787499622436) (lf 65424767508503) (lf 65424767508503)) (lf 761883) (lf 3326229)) (node (node (lf 7895918115861830975622) (lf 123159664394326) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389107765) (lf 8707908139066776682552) (lf 8389107765) (lf 8389107765)) (lf 133056612319460) (lf 3342681)) (node (node (lf 125355869642884) (lf 1130517866685792292) (lf 125355869642884) (lf 125355869642884)) (lf 1630279) (lf 9298226494919463764140) (lf 109961632350236))) (node (node (node (lf 1237127) (lf 86871619387416) (lf 1237127) (lf 1237127)) (node (lf 8781442908838841073806) (lf 6493992582353198022670) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1089988771796639890) (lf 139104664527069)) (node (node (lf 83418980732527781374738436) (lf 7822338320538517733428) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802505322663) (lf 7674737337554715590692) (lf 135802505322663) (lf 135802505322663)) (lf 6241820749) (lf 3309863)) (node (node (lf 12416393365) (lf 1153059502712422412) (lf 12416393365) (lf 12416393365)) (lf 4362592311) (lf 16443547845) (lf 3195245)) (node (node (lf 3825606695) (lf 1130504673351368752) (lf 3825606695) (lf 3825606695)) (lf 7047028805) (lf 16577880275) (lf 1294366))) (node (node (node (lf 1138699) (lf 117657945423896) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 7305649324896429572116) (lf 12148170899) (lf 12148170899)) (lf 1761367) (lf 70927023841345)) (node (node (lf 117108525670533) (lf 109964048269376) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953542169) (lf 9076870031144286797860) (lf 35737953542169) (lf 35737953542169)) (lf 794719) (lf 3506491)) (node (node (lf 990895282651873428) (lf 1130500273425743892) (lf 990895282651873428) (lf 990895282651873428)) (lf 17114325175) (lf 15638257863) (lf 3391869)) (node (node (lf 26941055131661) (lf 1153059505665212472) (lf 26941055131661) (lf 26941055131661)) (lf 15772246155) (lf 16443547861) (lf 116559910174766)))) (node (node (node (node (lf 1138821) (lf 112163071557696) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 1130538760359821392) (lf 130303739076749) (lf 130303739076749)) (lf 8117504253868195217548) (lf 9372058511608756486326)) (node (node (lf 112711552966797) (lf 7527082324569524437036) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025301) (lf 6494001601647080685604) (lf 134702591025301) (lf 134702591025301)) (lf 5839167513) (lf 3318163)) (node (node (lf 87421443301511) (lf 139651399532616) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564843) (lf 8781713125362212110384) (lf 1564843) (lf 1564843)) (lf 140752589668572) (lf 3457359)) (node (node (lf 6510092317) (lf 1130537656955863062) (lf 6510092317) (lf 6510092317)) (lf 11953868503918762827780) (lf 68726792478797) (lf 112160387203096))) (node (node (node (lf 13221601413) (lf 138552693194836) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122137102) (lf 6789140486433576091660) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 123709085556937) (lf 1024123)) (node (node (lf 95668115988614) (lf 112161863598126) (lf 95668115988614) (lf 95668115988614)) (node (lf 93694038668630720082395158) (lf 8560118002699601379364) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1810635) (lf 3326231)) (node (node (lf 7896026205551422750854) (lf 139654889193596) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 9003074065242245660740) (lf 12953559221) (lf 12953559221)) (lf 7047258181) (lf 3490139)) (node (node (lf 30239724199943) (lf 1153059504323035172) (lf 30239724199943) (lf 30239724199943)) (lf 126457260597382) (lf 140203773485231) (lf 123155772080156))) (node (node (node (lf 11208351879) (lf 98966247473176) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 7674584203072756809742) (lf 1450033) (lf 1450033)) (lf 7852433429) (lf 9445872513899808129212)) (node (node (lf 86321931657363) (lf 117659824472116) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 9002902910864219226148) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8389369885) (lf 3457327)) (node (node (lf 1286299) (lf 1130500273023090702) (lf 1286299) (lf 1286299)) (lf 4228309039) (lf 1892455) (lf 3482023)) (node (node (lf 7046832165) (lf 1130531061630828592) (lf 7046832165) (lf 7046832165)) (lf 13490512069) (lf 68727329415253) (lf 100067101294636))) (node (node (node (lf 9597722763) (lf 95667980976156) (lf 9597722763) (lf 9597722763)) (node (lf 16308920467) (lf 9445471637450629873684) (lf 16308920467) (lf 16308920467)) (lf 5839052823) (lf 141304359002337)) (node (node (lf 7822122132367603810436) (lf 7896161332227578953792) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115288719513) (lf 8560118003799113007142) (lf 106115288719513) (lf 106115288719513)) (lf 6376054815) (lf 3408193)) (node (node (lf 2080563215) (lf 1130517865612050452) (lf 2080563215) (lf 2080563215)) (lf 9371810785588483047582) (lf 16040911015) (lf 3506557)) (node (node (lf 59926672416805) (lf 1130533261996294212) (lf 59926672416805) (lf 59926672416805)) (lf 42336231399437) (lf 9298262528114529304756) (lf 100067638165556)))) (node (node (node (node (lf 1204363) (lf 138551351017536) (lf 1204363) (lf 1204363)) (node (lf 8707655931444491223180) (lf 1130537662458789992) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 8707854109071898083468) (lf 17249001705)) (node (node (lf 918828892453707914) (lf 7527172396562072010796) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857885867424759972) (lf 8560036937906308562980) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510256201) (lf 3514795)) (node (node (lf 118207768879239) (lf 8265105227498765598796) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056363) (lf 9002893914660080746552) (lf 2056363) (lf 2056363)) (lf 942183) (lf 3424597)) (node (node (lf 1297089473536032792) (lf 1130500274499485732) (lf 1297089473536032792) (lf 1297089473536032792)) (lf 125908377215173) (lf 13429720636300764741676) (lf 138548666662936))) (node (node (node (lf 1105927) (lf 1835104) (lf 1105927) (lf 1105927)) (node (lf 97318524477583) (lf 8781388846397831544844) (lf 97318524477583) (lf 97318524477583)) (lf 123159329734856) (lf 2056435)) (node (node (lf 12013707411) (lf 7379517383576880857140) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 9445561718239270469668) (lf 105015777091735) (lf 105015777091735)) (lf 2056415) (lf 3359007)) (node (node (lf 204823) (lf 1130500272888872972) (lf 204823) (lf 204823)) (node (lf 12685058221) (lf 9445831958406169002064) (lf 12685058221) (lf 12685058221)) (lf 6778560549) (lf 3162467)) (node (node (lf 127005875364007) (lf 1130512369261789222) (lf 127005875364007) (lf 127005875364007)) (lf 44535120453701) (lf 131407344877742) (lf 94568603549726))) (node (node (node (lf 13356032135) (lf 8265006119719660945432) (lf 13356032135) (lf 13356032135)) (node (lf 106114751783085) (lf 9076536752677232869390) (lf 106114751783085) (lf 106114751783085)) (lf 134705007206597) (lf 115457138711704186634616894)) (node (node (lf 117108525670547) (lf 7896071254737473241142) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515577) (lf 8781587017975575740452) (lf 1515577) (lf 1515577)) (lf 15101304989) (lf 3506485)) (node (node (lf 1286173) (lf 1130517865209397262) (lf 1286173) (lf 1286173)) (lf 8523341871) (lf 7047274535) (lf 3211639)) (node (node (lf 11745468587) (lf 1130511270958104632) (lf 11745468587) (lf 11745468587)) (lf 128107132035269) (lf 13724904574675183108148) (lf 1409068))) (node (node (node (lf 13624270987) (lf 100066027552796) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864357) (lf 9445669795834234535956) (lf 64325255864357) (lf 64325255864357)) (lf 103367511432038389123694614) (lf 17249050849)) (node (node (lf 7822230220957885309060) (lf 117660629778496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526453) (lf 9445624769733565399078) (lf 12953526453) (lf 12953526453)) (lf 15101321431) (lf 3195205)) (node (node (lf 999886538786652302) (lf 1130537656821645332) (lf 999886538786652302) (lf 999886538786652302)) (lf 8657575985) (lf 1908841) (lf 3408255)) (node (node (lf 90673421238059478307651596) (lf 1153059506470518852) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 59928820162573) (lf 69826975031351) (lf 123157382692916)))) (node (node (node (node (lf 4630618117) (lf 1638472) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 1130537662727225452) (lf 1433647) (lf 1433647)) (lf 7449665551) (lf 17248985273)) (node (node (lf 3154370575) (lf 123156845821996) (lf 3154370575) (lf 3154370575)) (node (lf 9002857885867424645268) (lf 7305703376888051138596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1549285556453179416) (lf 3162383)) (node (node (lf 100615985488007) (lf 117661971955796) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575917) (lf 9445624779629170049080) (lf 4362575917) (lf 4362575917)) (lf 1990885) (lf 3211609)) (node (node (lf 99517413499013) (lf 1130512369127571492) (lf 99517413499013) (lf 99517413499013)) (lf 954875284611965060) (lf 1135037413930598604) (lf 95667980976156))) (node (node (node (lf 2617434119) (lf 7084252369413516525592) (lf 2617434119) (lf 2617434119)) (node (lf 131403384971407) (lf 8707800028486463782924) (lf 131403384971407) (lf 131403384971407)) (lf 16309199059) (lf 114852675792889672658419772)) (node (node (lf 29139004497941) (lf 105565196386356) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617327796375) (lf 8707745998485074772004) (lf 100617327796375) (lf 100617327796375)) (lf 9224371956932425629850) (lf 3244321)) (node (node (lf 466969) (lf 1130517865075179532) (lf 466969) (lf 466969)) (lf 16980091053) (lf 15638241445) (lf 3211625)) (node (node (lf 1035927981531652230) (lf 1130534359494672422) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 57729796874311) (lf 7986913395) (lf 109961766567966))) (node (node (node (lf 13422870660) (lf 109961363914776) (lf 13422870660) (lf 13422870660)) (node (lf 12886352044) (lf 7674737325460087685134) (lf 12886352044) (lf 12886352044)) (lf 1098999269653364884) (lf 9445881521099197104318)) (node (node (lf 99516071190661) (lf 112162400469046) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543159) (lf 8707908128071660404772) (lf 4362543159) (lf 4362543159)) (lf 16980353229) (lf 3506487)) (node (node (lf 85837127663780156267462668) (lf 1130538755930636302) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12953575583) (lf 7986798631) (lf 3449251)) (node (node (lf 15772016811) (lf 1130533261190987832) (lf 15772016811) (lf 15772016811)) (lf 1044949476249747652) (lf 139104664576213) (lf 100067235512366))) (node (node (node (lf 42333143932933) (lf 7822338307344378200092) (lf 42333143932933) (lf 42333143932933)) (node (lf 93091568025198314593337364) (lf 7674584207470803320854) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1108007568553951430) (lf 1157564759124213952)) (node (node (lf 84022336846697872777953286) (lf 139650862661696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 516139) (lf 9003074048749571244070) (lf 516139) (lf 516139)) (lf 14967038111) (lf 3162439)) (node (node (lf 2080612377) (lf 1130500273559961622) (lf 2080612377) (lf 2080612377)) (lf 869299194305118384) (lf 128108541542600) (lf 3539327)) (node (node (lf 130304007577771) (lf 1130534361642156102) (lf 130304007577771) (lf 130304007577771)) (lf 114912724082829) (lf 16577880279) (lf 105565330604086))))))
set_option maxRecDepth 524288 in
private def p19818 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c962268021093e1c7c39287630e661bdc3ae83930a2a17ea393cac7026a1fdc556885d152a01840128a69027a212c309872715b521765638569037a01841648029004a2b6c55d8a6908da113409e885b10ba10f422e84ab08fd1fde5568131028229a46208a950e4e2b6c30b861315ba144456c829b0a1209e43fb47278ac2010c23682a50e4e303a620c569037a0b2408c8adb08da20d2393c7050dfe1ccc3b0875d0e3a17ec11985bf0e4d307e357881b94d21bae012805c826b2b1c53f813508de2ab409c83db157601043758a950ac20eac37f87610e3a127c250844b183d1c9e56c861d15b91bae09a8ac714fe11bc2bd81bd187a20d2357c0b3089a041424f86af0dd61c9a09aca7f155a04d453f8ac710362a5455682a30ac2010423783ab0e061d343568105016629a461fc02500bd212e5348aad15b20a6c13c884a903715a40de8a7f158e11bc40d8c3d8c1a121261dc025187304ec5344c37803e02cc2268159018d30d626e816498670c4c1214c3186b60b2c183837e985f008422680b307260414616c6f518471d8435442898e0a308c2fd428385120a0c18c4c2b8dee11343b1871f094530a62c085968813087c0b68be28803102420084be88f311e425f42338a1212820ffc23303fe01d40f14c278bfa149a163c2a103790b0616082c706310f361e6857e984b119c1d947398ec61ce428c4c238e661d72347c68f0df91d563b08754984318341d94099802e026260fcad90c3a142456e4c1d8b06168a60dc2bb03792e962c185b68287050c5d24c1983be0c6260bc16101e930560b78a4e98272b5c20f8a4e982315a422b4c0f8aba11b41d5420986da14040bc41fd841207f418c4c0d8e0a302e2bc87330e89302620f8ad6978314d42258392890f0f3c5e04485890a12cc2434c0780ae2e62602c43d0905300e226839298032ffc0828bf90e052ffe2ae847507550b4e2b8804b07610b46168830d05a52ff60118be097f700e40b781008d431d643504bf98e9a1ab214fc051075d0a6e14f830705352fde27b850c96ff015c5bf4bf5822613fc2414bf381ba137422f412d804601740098094825304b400a812897e300b40d140ed816a03b25a7c4d10a1916a600b8089169d16962d4851d0b492fbe3b686cb8e9e1b2a5f6c54b03552fae0378090837f0d941b481be97d30d8c1654be7816a049a5a4c22d0c622d225f2c06f01552f8e03780a697c301bc04a4bdf896e0c625d9c67d0a21144e1ae8bb283b302ac0ec806f0435144628984ab0a212f763bf86e986061bcc3744bdb85662f663bc86dd8ebe1b720b4c14f02d12f5e27d850c97ab01bc0494bd38e022f463b18750979f01bc0544bcd83b200625e5c35d06fd2f2602183aa978f15bc2934bc583ae090a5e1c9e304ea25da38bc76b0ebe1c5a5e0c02907452efe40a87b103021f1a5dec34906f12eee3b086fe8c7f18bc31f45c38c6e170a5dcc52f078a0e422e1c5c3097d2ede05a80ee813714041b6865e812f025c007809a8e6f0d9439b45ed86c218d42fe86730cb9177e2f685df0a4d2ed619585930c8505e60a88178976313e45d84bb383ae095c1244bb18c6a19d4496c3610cbd24ae47c892d0cce24aa327c4df0c9d03de319864d0c9e17042a0852681e303c400880f68713009c2a48387851a06a2032c389060a0e1a031c065001a018a343c04700c51a1600586870d090fa62c383e887ff01cc1ff809496c3095c5b04b9f80022e7a5d7c57107652eb61b58660975714fc2bf4457857206f222ac45508ae12fa5d4c56903792e9e2f586288d171a2c391849e8e37053c38d4ba5816a04aa330c6350cc12e8e28184328ea700d400c40cb800e000406546a38ec61a8a347c68f0ea52dd62a5803507411a9e39986fc8197032c5ba849e8d231c9c06386910d4d2e8600c815582aa01e25cfc49f16ee0e4a5cec74d0e452e6e03b80a88e3712fc185816a8d6f1c6c35b4b478ada15d4122470f968e1c3a5ccc575075d2e5e2b981bc972b10bc28646b389ae1aca5c9c33d02cd2e4607380d700312e3e06980e10031059e26e8166971b136422e4b8b8aea0eca5c4c6f90d3b1d6434e4b79829e2de2385c7750e152e1e37d8b858e9a1a923a4c7590e912dd65ba86a2970718cc3274b818ec61bda5bfc57503792df63a487590df11a5634a870e8d931da4364471b8eea1d92349c6930e352dc60a78b7096f713845bcc33302d12dde37b8b758ec61c7a047c4e1011d2dc62718b7096e71bdc3b1873e96e30d040b44b6f8b0616825b6c6d50ebe1daa5b5c56b0b652da60eb824496cf148c29285b296cb146c28e85b296c71dcc3b24b6186620dfa59ec2f516792d7e189824c96bb02340b44b4b8c5e2d2a5adc04500be003c0544b4d868e2d325accb5306f105ee052817a8da71da43694b5784ca2d560eb833706312d4e3b386ee96a30ce406d8b3a969f05a40b2833901e52d3613182b29697133c320473782a204440bc45bb8a8e0e8a2dcc5b90a4216ea056c0ad002602ba378c77f06f21a6634c86f08d071a0c39b851896932d1432c4b478e9e1dea5a2c77b0d9f1d3c36746cd8eea1b325a1c0b500312d060a8817a8ecf1da43b34b3f8eea1ada3bec77d0d731cd435c47738eea1dca59ec32f06fd023e0a7808f0d670cf40b446978d2e1aca0b3c14f01ba059a59dc14f02cd) (ReplayFast.packedGroup 6 0x29a45cb801a82030ed41e78abb026a155c063c52f00db1d445bd403f826a006c0a289a6803729fc0368041158e006c01c8a4f0aea02a4550803f0bf22ab2054c049046e06ea036c03f0036012403c86ad0aea11f2035c2170612087201fca7f026e04d453f803f003601240208ac70aea16f456d84710aa60ebc1da83cf157614bc5cf857908961d0c56c874d0e4608ca01fca7f026e29fc00d85bd15b611c403c8b7f0542012401f8ad7076a0f3c60f8aba807f006c03c8b7f054201242ba85bd15b629fc2388135028e29a46058abb079e0eba00dca7f026e29fc54a8add007e01e4025806b103600fc03c806b0096006c02e406b826a00fc03c8727079e2aec1da804b0aae26944d0814714d202cc2268b7b00421bf437a86fb0e661d843a686c70d021aa4352800b186e031c0338a3302ba056c0358a4f00da02a41568baf15b502a601f81b3081203fa036c467020205b4054406b807e05bc5fd806d00d603fc235846905520aac25483030dce1cba393cc13028e29a400d803f00f2012c02f401b8052008c00d8abb0e4e28ca00dc135003600a455d83c71895304e01f80790096304c1568adb0ae20eba609c03f15af01e456b804b026a1b840308a6900522aec605c52f078e30ba56ecadd15291ab609a8aad0d5a315256bc46708e20b4c56d46ad80f2012c2ba83af026a302c03c8575009606ec11c8ad70aa208dc5278b7f054229fc5568139079e2aec2978c1315b611c40b781070d5a1d343a18578982701e42ba804b18422dfa108c2110631302e09a8aad03a62a825d6cc25093d2dee0108c4a8f5b005c048407980f230e43d68a7f004a011c03c8b57826201723d6c13700f11bfe1b18b568dcf1cd437345bd80922e1a03cc079026a16f40a38aad18aa01e42de8147155a1bfc2fc8aa08dff012409a8ac70aaa0f0403c85bd028229fc23783ab0e061d3435686ff0ae606f40dd82a1046e305408346ff809204d456383c100f216f40a08a7f08de15541d586ff0ec21c7424f844909421c0c3a686ad028e2ab4012857713462b6c24282a7020e05b40b78183149e08dc0dd825d17c6017c3d6851b16f60e941ef45f983a604d22dec135158e0f0403c80250aaa17e45d68a7f08de0eac38286ff0e661d843a2871d093e112402e801501e60a3c2de4bad80f22e5e012804700b917e62fc8add826a269e0e58aac8bf32a5402486eb00f317e454a807914d22b1c56e8a7f028a269a56ec1350782155423783ab0dfe1c0c3b0874d0e3a1ab424f8105089e0ab462449a7826a2b1c1e0807914d215dc02389a715b6185456c844f15ba00a402e4add87be118442d49a7826a0f042368c0f0dfe1d8438e849f089e2b64119c61f04662b723aec02108a20e4c3a8cc0b0df917e603c8a69026a2b1c2aa8049170e2b6c1e0846d181e1c1437f87030e661d843a687450eba1c74356849f089e2b642fc82a10572041453f45f980922e1c56d8135037a15bc56b8c450ca615e428a85f88b7b2b64205c52d0af10b1e27e8bac80f304d45568c55158e04d455683c114d21554024807914fe02cc237875107562b6c3818573058d01e60248ac7189e04d455683c114d215544d389a303a62e5c5508adb08da303c38286ff0e661d843ae871d093e08cc224844f089a2b7456c8abb0a8e00a41d28c1305420b1415f810b0bf600642de807904ba09641bd8231979a0c6203cc3e5036e08e411882370a4e01e4205858a982704d40e98aa10092304c5634c4f826a2ab46278c5583962a52629c56b0b06149a627c135078229a42aa8049189e2b6c2b98c5314fe11bc1d58703058f1d3435682c70209314e5348c4f15b631460248b96989f04d41e0846d181e1bfc3b0871d093e113455d8029189b012402e4b9785922e5a0dfc1bf02e916a627085a88e2b1da438a4c4b8a5e300a624cadb0c2a2b62623c057171507fe2c281fe982706e411b82391825311630f8adc988711bc1d54c4185722dfa60dc073097d302602883b2970f15cc60d4105816604cc08246e1828e1b8223cc47b08f111f61da83ae80ab015423e83b095ab136422f4135970e2b542b38135076a1d5e02583ae8ab315642c085fb0e721d5a5d4c5630afd2e1e5638c09008a293c56a8ba9170e2b1a3a3c7630e8d30265638135076a0ee455d8c018052017a5d4c56318112e1e56a813507722aec1da853d0afd217629a84510bad1a7e3b0869e909707c429983f918511b86012806085131dd43708302826b04d40258135006e2b54563884b008e012453f8a950ac2186c3108adb15b211bc60785bf055a0a22425cac7006e2ab40238049008a29fc54a8a4f0546158409c846f07561c0c3a686ad02de041a3fbc5250b6d1d4623a82a718011c9e5c38c36826b2b5409a856707aa0eba2e9c60d05a111960a08060826b2b5456381350c46186c3108add15b62b642ae846d0b7e119453f814518222a540218c0f0e021c1437f87630e661d8437b87510eba1c742fc872700c20f6c55d85350896174c332849c8e4f006c0148bc1157511962ae804117fe1c14399875d0bf60a841568ba9152904d65638aad026a1c9c2bd83db1576212c54a813f0fee1bac55d8aad14d2113442e8adb0c262b6414d8279109a118623084ad08c921762b0846d054a1c92425caad027e06f41648adb08da157415087f71036)) (q (ReplayFast.packedGroup 6 0x76023801b0a0e00a437e83b50e52072c52481450de628b400e813b0326290200ec01d14ae02c6607846d0f7d007615e81430256185452080b114aa00740ac844f0d211af65b3860e824f01b400d89a70dfa01b41ef801b121228dc09388408d0f14ac606440b843e0972093c40b0dfa0ed400d841b0a0e049c11aca7d026e05bc3c989a50f05049e2dd8029008e1bcc0938193816a2f9c0a18365168212d428085b9046a2e82093c41b146201a428389a314ce04ec00e812703261af434486870e42020c25183eb07ee2a02093c03b02da027c093812901620a8432686c703652a0622483a50a86151c535844f15c5102e37e83b5003605140a3841b0a0e29f4533840b15a21d8415682f31009102e0988a8109462e743a1861508162b3a540c44f0c2a2b3a51bc06d003628dc4204a6d8a5615e251bc06d0036106c0e58aaa80db006c025806d152e2912147cbb30f7901b637e83cf00960ed400d806d14a2292c2ab852f0396292414786f3145a1d443af428f828e2a8c520406d95421bf41e7804b076a006c54886af0de601b454a803b083a0ecc2b8856d15022b9c51b813702de0ab4238875f185a041a036c04b0de601b40128143016a2f9c15b8b41096612ac25a801902aa0c240b480ed176e0a3c22d406d8096107454a83b30aae14bc2b6806d14d92ab639f85789547141c09d8aa28d5f1bf402583b5003605140a3803b083a0ecc2b8856d14da2a0457382ad08e21aba348c69109452a4637e83cf00962a4400d4aa398561b62550c04b0036107454a83b30ada072c5594a9b86da14045a04a97883a0ecc2b68a9a952b10741d9856d15c12a4620e83b30ada2b0237ec6fd00c51d7e00f875e951f106c00d49a788362a4a484c5570ac22b223acc36902b91cb61998b3a8e0f0d7c0ae46fd8e4e1c1c526872d148611bc4d386fd0036141c48485110eb21ca2541c0211781269e39386fd02621cb400d87071486269c5284a7f88da2a0a534c3ab0f7f1c0c5ce84a08e0f1c9c37e872d00361c1c0b7881d134a1efa382c26701751bf600d87050df9294e40380fd1069293e13580ba9467188422f47198e322abc54881c915391bde26c845d0972103a01cc0490e25002e01c8ab91462299c00f80690166002c37b476188de11c45684707883629f2346c68d0df11bf6383804b0dfa1d824d3ca4d008211bc2aa83ab0e062e7428384a0873f0e841cf854708bd269627d8176934728c40ac8a6693431cf42bc492d8092017a40ec507103916ee20e841b1599116622c85ba8e4f012c1d6472380961bf2382c72700961c1429e8ba90e46006a42dc5690afd1cd628081748e4f1c1437e87348e0b006c393804b0e09210620d8ac890370f940aa475b85460a94541474d8a7215fa396c81b008e1d6c37e874d004a008c396801a9037011c3ad86fd0e9a00a4383801a8eeb2a4c55581c7153d1d3e3a78aaa8ed32b2454981c9153d1d6e3b1801b0e9a00a4011875b004a1cb23adc0470eb51d8e02383ac8eb70eb43ad8ac9078a2ae23b0c3c907862af23afc3f51771170631685c10c551d6e1df83b715791d662b1857f0ce22d923a7ca9f03a62b223a6c04700bd1cee5b28ba88e6b006c38287070a7a2ea43914733816a2f9c09583650e6313ec5a0472f8cfa0192396c72f083629043968a2c8e5f28c4533872d8a0e056440e87a70e57135c0b247238e461ca620d841914a51c9e1d6870500351c8e526841d15991c6638c8aa3038e2a5a38cc1cb03a62a3a389c2390e1315bc0dd470787860ef455c400b970a002a382c3c9077a2b221d8c57507611bf62b383b08d5f04cc35740af809a02ba0dfc151037d1bde09d8c368de7008c02e46e7808a0172372c62f17691b8e2708b5c8c8b18bc322415f8296057a370c2d9169905c60a6817082f70da40bd465b8c62196a32bc6310cad195631886548c8318bc32046438c5e190a32cc6310cb11b661e38b7a8d771bcc35d46b58de61ad236ac7350e311afe39a87088c9b1ccc32646b38e661c12356c74f0e0d1aa63af86d48cbb1da432e464f8ed2193a32fc7750cbd1a963ba86d88d371d343ad468d8eb21c4a344c7590d7d1a1e3b1869a8a331cec28c44a98e6212a2340c72d0951197e39484a88cbb1cac25443038dca0c0a327c6e30605002e344800a8c9b1a34005464b8a4a1682324c14f186917e626b8bd68b9718cc327458b86ba2d8223ec6351259115e029845688d315a45d54409829e1aca05dc15301750ebe31b85ca855718d432e42a98c6a197a0b1c14f02c505960a7816482d7053c0b542338c72162a10ec6330c99085e319864a82fb18cc324417782a205da0bac15102f905760a88174826b0cb45a540558ae2015204dc053182101e631a809a807b00f40218a44807f10141d0401b82ba00fc00d804700f204d42bb805d00520f7a0aec0790d0e006a03cc03f158e01e40218a95007a293c00d8047026a051455681d3154208dc057c0af022206e20adc109003100fe01f81310036011c61d805c807f00fc00d8047173200fc0ae815b1559057662a813482b7006c0a28047134604d403086e10052008c5348abb146611341e3815910b630d44204101828a1a1a01fc03f0036011c012814100b900fe01f8a950aea04d41e78abb076a006c0238a69089a2dec37b87630e3e2eb201fc03f0202) (ReplayFast.packedGroup 6 0x2db413f470f8cb21c3c2114759887a116a3a7c0e916751cce2f2821c8e53178c10e472597ba196a1c2c35d07091c8e26b872c8e4317dc32b47138cfa1b0a384c4d10d8612cc22d46fd89ee143a375c323098e0204363c0c502bd1b0e268850e8d7f1afc3b746ad8eda1ab41fd46c18a4a167a357c03103451aae1ac81710cae03e42f882ce8d43135c5bc469f89ae05a2348c35b05de0e0a345c14117cd1a2629f8685804e069a1eac3d50e451a060268b42860702dc138422d845a1b3c18140a1809e0282323c5230fed177e01681a68b8b15240d243cd8a7a0f3220bc54b082d16ee27f8b408b13171413845858056305a2afc0310a920a4c0d443e98a9600d41d2407380e60fa2250c58903c5116605a828b01e5105e01a83a288232dcc1c8403f8a7a0f5c01f40338066116201fc02f007d102e1fd86ad0d010f4614581a88573159c15c43ab87c608ca1c7c265059d0ae61e8829e856f15d40dd428f8a9206a211ec4ab090508d608680ba842314fc0d342038bd611820efc54b035106fe0b787c0832f00a41ec805e832b152c0d34193840a069a09fc01d08de04de34587028267011c0a2805c824f009c0d1410580963002077c04b07aa017a057c237015d03b606d833909c22cea059c411095e105a050c2410e11019e2378a7e803b01046214003803a000c37e83b50036019c52680a10166290c020846f01da16f452b8bff0e062fe439480490ade06f415081050dd62902076c01d00ce29340598a4308de0284524813910cd02ce050801d00ce293400186fd0036314452b855d00920ed4283846d016629442b483db013606f45258a49054204fc43287250e662902059c0490e5215bc01c81bd148e0ae40e98a48814300740508a4300ce29342378834814300740338a4d0006006c0a28c511492295c283846d10661ca4288867d0072204c1b98a4680770c6410185850075024e0ef852680e311c42fd401d951e007201ec589007701c40f1401d8006024c0338ac9016600ec00e8aaa807715a4024809b0b7a028200ec0b300060124049801b0a0e019c56485690376087c09f801d14fa06fc0b7884300761d8430b8510803b0074049801b0dfa141c0338373027e02cc0018ac90ad201240de81bb06c60f6c55c899f133a0ed415f85bb047a00f418c8a67004a1ccc42b8333065e03b2059c0030126007400d86fd0a0e019c5648569009206f40dd836307b62ae4059837306ee2aac3118ad2816701241da801b01de29f40df816f016503be098899f133a050415f8a67089a008425181950e420fac1fa83f30d1228c4565819702ae025c101821081670a3c3e240938126000c00d801d0aee019c12780490e9e16f42dd856f037a0ae4050ca7d037e05bc09b87611085024e001801b003a15dc033824f009216ec2b781bd05e61d3a041c76114f900760018049003a006c00180490e2616ec033cc47000500765c58a9e80130d7c1c240038dfa000c5228009148e007452681c914a2006c283806714ae11b449381c70a22188c52440678c36071c524401d948e0f540e48a5080072a3c001400b8a6601a400f81f1010a2e241c840038036000c549804b152d000e37e8009001600741ea8775153e088400d8507000629f409b816f0076188c288403b908a1d6442440038dfa0024005801d07aa1dd454f822107b62ae400d803b076a011c2dd80670276299c5f3814302da0a8415e8ad10abe06cc36086c317021a8405080031782020a033c0470dfa0f541ed8ab90036141c1da803d0dd6299a01ec563089a008425181950e3e0fac1f98b8115962f0429c8583159e218c2ef859e803b002400d87690096107454a83b3039215b4553400b8036106c37e801b0016016454b8a9280171bf402d813100120ed400d803b003a05140a3803d07aa0f6c2838a7d14ce2ae400580b3089a008434881950946055c1f5871f0126019c342403d80121da43578a90803b1c641ea877480131bf400e83d500122914526803d0ac203ba07fc44d0266127a077c6fd07aa29341da801b01de290c23780ff03260eaa077c01b0dfa141c1ed8a4b07aa29341da8047024e1bcc516801f07ea03bc09f813b149229040a182b717ce1ccc15e8b4114ae12ac25a846d081e245a077c04712960654224844d1482009439980b501de21842d48018832b128c5bb838e824f04c40a08a4100421134251871f0e3a2e045dd8bc1181e29543098a5680131bf400e83d500122a3c5494009951e002207fc507026e1282041c621159d002637e801d07aa0f6c55c83b50036020c2838009046a1bca004c03b0262191c0a38141155629f415181270d561b1c0b786f50df21a7c611868901fe0654004837108160282355c16f0006001407f86ab0d421a240508195043e0dc412e464794ce008422684a30e3e2e045e08393071e2b3c29983eb1596082c12f80970b4a0ccc3238b3a81071bf400e83d507b62ae41da801b14620fd4034850701061efc012805d046b011c11a47bf946201a41fa8083003e00ec0a38141155629f40b782a3024e1b1c37a86f90d3e1a740508085043e079412c46c79782184c567412785a21d8440240839462007c53389a3089a020c5c4838e80db0d9c18c401d80da1bf41ef8127148a29445268909007a1bf41da801b0a0e0074521813708de29a20c9cb9d0e05))) (q (q (ReplayFast.packedGroup 6 0xcac0fb8bef0c89078e14b8545189106c60f18318835f06c40d78518824b01340924c858ce62a5a641c4d908192bb60e88aec98e331c41674c81897612c422e441187f210423a0c7490e811936022804904850a0608a864c841f083c0b54201866e0a041004c7f86be0e0a63ec56f0b69110e25a808702a909a622185ff0bba09a263dc26505950806100831898f305e40268b4098ef0cdc072808b02c51bce02e86f3004a058a63ac7650ee61c82639c9e7143607444d74c718ae6013c0dd4be5808a2f92637c047025531b6011821298b3140462c4c6b809206f2616c607182126862258b188d07137461645f58be617d434189a098d30c8432047758bd6038c14d436b86d616c412285730cc103362788774819300bc22e4005819a00140644c678c72076c18c4c65866e06842f4829682b7043c0ad4c63808a017a5f9c10912952d5621e8bf282a7054c1338b54989f0294627419f833e037c14d41fb81ca07ea630c19905292f8e5f1800d17c1317e2df868e98bb2d040378c3498b7140439b4c5986322d0462bc07518692df65be859698ab0f9461a4c5386260c2414b4c4f81460062625c0d1003109a613483ae8d1f1a3c5414c49852e0a6401881a6858f18141634c2581c63092622c0d5003130ee1228c3b0491078e1f183e503c5310e0ee824c98732cec61c8168842300b41084c3b809e06f261cc02b012930de0b48b3b00562f8261ac179168201340554c2f809206e25d5cc11175601e2330c50106da1982616c0e902d530ae2d88526982b137460a4193805a064a3a7c3390e9d309e0718460984b0e542304c238a4e30840db82cc8b9f173c39c4c218c02182c2934c0386722cea42dc3dd10b516a600785a897ff15445364ab9866a2ae256dc43d15b50fee21483fa90930ce4424420b867e082a010c02118051c861a9872097f70cec5fd4bdd80962f720d2c549034929062648a408d17011c345474f89ba1d3a4d3c4d5134d01060208bfe97cf0d7c39846e3829e1b8a0bdc15102f50ec61998166850f0a1c5f34195806a065210ec4e30439015e02b83b097db00d45f6447d86c211f462982aa983f0d7c5a54c1d89f6143a60bc16916ee025260acb3b02d201bc5c84c1381ce05aa390c4ed0e41269619e89a4982314041b682aa89530f8426384a8945b17ac5164c0b82220d941654bfb8bca085a5f4c33506be2ae2301c603184d1cd61b68734813300ac0b080990b092f9e05b858897bb0f4c5cc4bd7808e02d40a0812a977315b42d947af82fe061c3d7491b825e05221ebc3d7123503065dc878901821e825dcc0c501861e025dbc02d176d29fe156847111c5217601a8a7e8d1f1a3c42e4bb78a8a083c0d34bb587be017a5d7c24d04b92eb60138a7e925714244954bab8ad616da53fc20714fd2e8612682589733008c02f4b97847602b21c3c38703522e2e145845e8d1b1a341c847c58f8a05fc3d74543899e0cb432142b780ae0ada1d0c54300520f641d0474d8ad21d325c4c02502911d2e1fa874a879b159c1e64b858fd2205412887d696f7158c2d9491b8a860e822d1c5210b450e8620183a08e97141448d400b87f2002a353c74b0d4e0e4209bc46d026e303a0d2c28d0349080e2a1854108b503ae075820296ef2dc40158acc96e7063c0c8878096db0474090801896c3077412443fb89820fea091c36509fe048c0bc4b5d86ca04440ae4b4d89fe044c0bb4b4b89fe044c0bc42fd86ae16b45a441fb811a05aa0fac1fb05fa07d252ac7a503061ef2059c435016508761a0821c8d5b13343568a5494a3138c5284acd89c62b325a1c0db05352b9e2a085a10a4a17ba570c54903552b5e2718ad68497181427e82aa848f092c187824695bb03743244a8186722a0256dc0dd08b92b6626b8b5095af036c566c3411675172e1a08b71080e172a33ac3610cea2a5a565c6a50da12b1e2e8827e9583111405d4abd80ca2aee1ae825895730bec559c6790705219633a833509aa219410e4aaf866a19ec3484aa786ba0ccc551c2fb0cfa0e0a52bc2fb14ad2a8633e850e8efb13d41ac85f70ef92a7e26b8675151d2a5e19782f507052a5602781b895230d6427a8658951f13e42874a8181b6058a53fc545034d29f619486eb0ba21ad43b88a5494bb027c52e45c78b8e111a3bec0fd0cb61df40b84a6985ee0e0a533c5450349295e199838294ab164c266864494a30d045c14a4d89f219c428746e5899a1b92525c34102cd29262e889a287f70f841fd4a478cee1cca522c541183919360da8be88a33193428c4a43869a195a397c2fb0e5d290619385d10c8128de198820b102528c65ac8640945b038c22f49a589ae26924d3c4f90cde143a4d2c409167600ac04380cf0031268e19387690c8126762a383a09297110405d491785f60dfa392c4f30e49242610c82130a8a06a2432c36109f20e0c30a82aa90c30d84339833105f60e0a105cb7109c6082c5c1484981b60a621c2c33104ae0e12422c43d09010ac60d682b090870f84211484181c60a62419c2af02de08ba360c51f0d81204e17d80648fef19f43e0c4310a211c9604f81708d7b15ac35e471189f61cda35dc6310bee098c39242f186b60bc41c14473813e13cc31885ad08461c3438886950cba1aec3bd817108e6196a387c4f107c21c3a3dfc49b109d1dd62d686588ed3) (ReplayFast.packedGroup 6 0x244031883701661c2466687be8fef12e4257845a8f7f22742c98912812320b42be80630a0610dc29e85390c261efc1988091104e164c3eb474b98fe01941988258886f15f428e851f0c36159430b843706621efc059874b105902ce03180b30fed1efe2be80630a7a147c30d86130aca185c23080e1028203bc3df8845087a12ac22d474b8c26186c2be853f0a7214f43a58ae319a22cba3dfc38305e20d84307474b8c2e184c30d853f0afa018c66485d11641141646a85d1124910de21b86130c3614fc30b8cca886f185c30d857d0a7e14e429e80650f7e10dc3a5883715fe066c57284350a091d2e5d88062886f14f430986170e1209641ae853d0c26118429c853f0afa186c30b80630282009452b8091125a0e0c663843716020c1c3a582cb05b62bdc51c88e48f7f185c309861b0afa14fc29c853d00ca09641ae87bf08c21c244688063004a295c048892d1472331c21b8b0115ee1d2a3dfc6170afa14e429e88c5119a2c843df8bb1999a1fda590c57d118a125c4684aff91322be624b889c8a0b141400d4a398a122b923a5cb1516562c843a58a3895ef2bfc0e1827715f21414468438195a62bdc0e18b1e81670cc42698aa307022ec2048c46107620384059809100bd334e26c845a966f006c59b827716493346225844d15fe29ec667c02512592bfe59481c315fd2c065958ae503862c025c4cc51171224b2666c4d30e5e0964287835d096a295c20a8cc781222e625d8c35b198d0e06198836117620e0412b85b699970cbc04a83829993025454b475989a21d62663c6fd0c1d2b4e56983b9158932ee19a82168c07098c3014c3186d2140454d8c1182f2042462745998cda136c2cc8c108b370b641bc420f8cf232ea100c14f040212c4107435185de30c219fc33f0b3503f61a880fc97e7034c5f940cd86ae0332355c4f50d551aee1a986ba88e70d6423948a186a6228261ec11918791dd617c8774846b034411a43a58a8e0e92662c6e50fa115d62ba85268467314423f41e183c208ca107c3370516083a04ac30d060a0a5a00bc017002202525e5c32f1795330e03a83188d070ce434142678a06099a60bc5450b4d1ebe24c8810846b111411a479b89c62dc40378c168f071e0c429849311dd1e0e24c848b10a91e063ed87ed04a22062133c2670f0606343cd42678f5e060c3c041f78b2607540fb423584ce08d265ac4c3098220a2149c19508ba0a4c22d480d901a1e9e0c787a6989700ac6254c6f804a312c0304bed80962dce013805e94ab009c631406d8c6a09940364a4596e61e940c6878c8f7329540c781890f351eb63dc82530f790ac61a782b08d5b1ab40c381910f791ab63c181890f1905c62c9832b0d5903f627780fd02e11cce2ed873289b7136c3d6412582a204940ba4833843a291452846cd8d9a1a944194143828600225b1cb630c852b6e1318cb485a304540da82d094ef2fc435781628587137456d42bd8a8a06aa11fcbed03561514206412581720c62053c0a7024908b60ea822c83fb022c06c816281730b0c05c414398220ccc63f836d0a0205e415e8c79153601e40a7863501720c6411f81fd02c6092c0a146e384ea29da007c00f0dc52f660a281788bc32acc637459d804e0172053c017002a029a2cdc59d0bc2085a2ccc5990b3502e605c85c98b9209c2363c23b1025040e1a985f702062f6415844cb864a132c3634cb989c2036465c46f18de21c825dec32105b229045a9cb5317792d165a2822a908317ac4204cc181fa31c2379c3330de532a665482709827137419e808b182532fe5e78c448417082c0044cbd89fe301255dcabb0705227e0cd889e94cf1714533821699770cd43944cb9811a059265bc3210c852d865b88b77182e2f845b047698ed2191262ac4b518a932d60ea83230c9d002619980088c8b0c9c3224cb385ba09fa658cacd16ee03ca624c4d9082a31242094caf8a8a167a656c017002a02aa655c605180931261ca843497b70b74159427d84c609f2083c353020617dc07d8bda8187174426480c31345040e2768c48800f041c00381028e53136c394491786be245a301c0fb18e1166e30184df89be166a654cb670499329e184804e847701e411d8a9a8b37166c2f0817c994b159c29347ad8bc605f22c2c02b0f5a1612651c3670c0e128633982aa847f08fc2504c31822230c2638c3530bee2f6c3904c0b96ba04446388c0a85ff00b4117c53f035108ae11782ff04552b1e0628ac69943179c2ed8c2a993f179c3164c9d899e03145244c9b821209c20efc03503bd326602280aa992f0d7412b83809567004400a805c8e67179c29345d986761cca2eac33b05ee2aca28ac5d90a2a1752615c5af1855013e1248245009e2f3a64ac013001a0252649c02312591bce1b486f299230ce42ef46f38de60294023815c991f2ff45a04c899912009c14a45df81b6177c5404c438ad6310c00c463f83ba022440d41eb83d618fa646c53f0a760a6a645c43d171b0e545c645418a821682644c2950a32069a643c5450b4131262fb865a983309942f485dd1845047e31c8c188237047c08d8018988b0924121856f03792fbe1b68c5c8dc7003405544a180ea1282048c023002602420fdc4e1067207ea2d4c74f0672053c27080ed0dc616a46228c028bbf14642ef82948a330a542a4829883ef)) (q (ReplayFast.packedGroup 6 0xf244f54505815a055226fc4df077e0f144f444df93f20eec4f544db87820f1c4f444a19372010c4fc449b8c7218dc2a58526892b14c422583f3071911ee2aa8557136d11ae297852d13e510b61f985330d1a10b221bc04916e50e4e41c8593104d0e2e1998162870311b42ae85fa86771f5c12a881485d30cec26a8a4685c70db464242b986c21282116c4fb06be05e2003c46f000d085e09f846f0a2e127c2eb8bd10e3d0846023802508c9067623d82d2800b056400240eb812203aa0c0c205032905f6102821081d715942bf40e9869e08b204cc561179102561fc801f0d4e212a048c57d103e03a40be86170c26186c29f853d0122025407582e905be06040ce84910132218c38488688133185c30985390a7a186c2be853f0122026441c821702fa025407480eb05d20b7c0c0819d09220a6c3ba814111c2248c171860704ca249463286670f7e2cc20cec91f0eea219a0c0c497091a249c43388e316861c444418181111903ae48580ea812b185c309861b0a7e02442be817d01d2314c14d860d012a03ac24b849b11f2216427b81410a1e144425684af0902012c15c8bdd02aa31ba04ac09505be06745a1887716960604442421781d2186c29f861302fa0a6c2be82170772112c61f804900962bd40e18ace867f134c52642e38c36184c29f80950afa147c2b2861709a6293437e8b8918f6183a10bc3b90a7e02440be80e901d60b7c10b88e10eea067210bc6170c26186c2be853f0a7214f40488099107205f407480eb05d20a6c306860704ca0a5c1c582170cce24943ba886a842f14f429f8ccf07010676174885081d723cc3ba885905c62364306849511ed03a607586170c26186c29c853d0afa14fc04880991072137c0be85f111ce03a4483819d11ca199c48688d5121e10dc247885f168621f41a3819d0cce243c27c843909920c8414d80bd08962ca410b890309a6143a10bc14b0c5e164c1f683f91132057c63286b104c21a9432f846b056506764d08b2c81d7184c30d86170afa14f42b280eb145e1412075cb1907721472074c53d02fa03ac309861b0a7e0a6c07487750afa085c58b833f0772067458e42178a7a05f407586130c3614fc14d80e90eea185c29c857d0122026441c84db042e28bc19f4217842e0cfe42f818b10f9085e1dc8b1f033b012c030417d8c2e184c29e809102fa22fc10b8393067e06721c9c46105d2213c06e8875031e1c24468433f8c2614f410b87f70afa05f446280910c2e186c29f8539013220e426d8a2f07860ee45958b25163e0cfc5ee88c909b2105210bc17d012222fc30b86130c3615f429f85390a7a026441c88cd0726085c22584da842f233410b88c4872715f40be88c5012222fc0ce821785be22f4306848d119d06762be817d113e23120bec6170c26186c2be853f0a7214f40488099107214a42f8832702fa239c172819d120e174458b8b2d089a199c48788d50c0e181446e826304fe1b4435286e108de0f5458e419d85ca0c9c2f8844908c202f410b8b17156a2cb40ce866b0cce0e4c48788d50df6181c5ce88dd0946098c07d827f15961b8210bc44905ca28ec447863d156e06745e086fb173a085c24e8191093d085e23082170926217c06e87a6911f0b94595866b042f1c24486417d8c2e184c30d857d0a7e14e429e8091013220e40be84611232085c51d888f14720ee458d804b187d223e30b861b0a7e14e429e86130afa024404c88391476159431e888f0c2e024416d827711b2183446f4a3b89b609dc562863d157d085e10b8a3985b6236430688f709221c2447c42178fee085c58b88eb077213646418b1d17ba105248cc6130c3614f417285050c2e184c30d85390afa14fc29e8091013220e41728565123228be30b86130c3614e42be853f0a7a024404c88390aca18f458a83b90eae2c6a48ccb191656223e1dc888e91bf14f429f83d515a5227e29e861b0c26141658b83b911bd05f630b86130c3615f429f85390a7a024404c88390aca05f428288f30ba2227c16d88d90c1a242e24688f6913f0ee444f45058c2e184c30d85390a7a02442be853f013220e40be856505ca0ee446f888f16562c6c33383d50c0a141246fc6130c3615f42b2889f8eae2c72447c63d0a3b1d5c58f417d82fa23cc17284df962e136e58c863d16290cfe31e83f9164a2c7c5ee8a3c842f2ca458b83c307720fe45918b1d17ba28ea0bec5d1162e123417282db11ee183446c409994a22fec26d833f042e137c0be84d5013223e4473849711e5026628e887d118a241c44c890305ca03140cd808114ca0264517451d8a3a0b9446f88d08a3b227c28e888f11bf125c466489f956a2adc554844b0a12248a447c89f11a114760cd8af9113d0e2e182830700aa015c16540918122184c29c8617197620e2059c3f903e6223a048ca390c2e159430d851f0a3a15f429c853d0122018c0598497121620da059c0911472184c30d857d0a7e14f457188df071602ca46fc06315862c5c0e18b8915e502ce57186170c26186c29f85650a3e14742be80911472018c66488c9092e123441b89190166183444d88df03360b6c55a4ae38c2e184c30d853f0afa02440318cc90ba21fe251cc57d103d242e0598ccc91cb122c33288d5921e181448544378c0e2372048c4370a7a14e42be851d0a3e186c30985650c2e) (q (ReplayFast.packedGroup 6 0x18cc65740af8836256a01bc41b126100761468c810bdd000601b8007004e00042a4855f07120a3c0d3827301fe007429780c712d2072c0e9896512ce14e401c820512e625d44998bff003e104200ec007006e009c000855f07120a3c13980ff0aaa275c2cf81cb03a626d44e48039189a27c45ff873d1776007420f8983015e254a063c007006e009c000855f07120a3c13980ff0aaa031a07fcc8113da25c44ee844d0196286430880fe819704f423680cb026d03fe4ee830b096e0c442588a1b0706143c284837511e1000601b8007061612c418a84bb08b600044f68a17089603fc4ee8139131204fc14c897104f21fd209fc0470282167209cc9dd089614d41d3830b096e0c4425d80f908de11a409c84810ac2156c10b89bb142a0b9401c837f11dd03fe29a800701e625c401086fb173a0ab44c4846f01fd000625d84b108b6009c003855508d600044f9813f003a263c0998001000e155425d84b108b611ac4f9813f003a263c01389e30396074c4e089d318a214e401c8a1f189a08dc511413f800e1c043598b810e8a00844bb80f313c6072c0e989c113a614e401c8a1f17fe288a000c46b0aaa001c0008c0d00390006000813f097612c422d802706160c541dd838108b2011c24e89b303a626c402e814105322cec4b281a304f208144388159126912760238027097a0c2c2588315039607244eb89c70a72277c02e8141053225a459d81a3040a105449c83f902b221fa22cc97d039626021c0c027000e18e431a8381055a25f40e4857b01e6258436c8b810e7e2ffc5b5898c855b009c0994001827e12ec258845b055a00041ddc44b089e260c4b583bb028a1162000c13f055a009c01b86290b6a00041c0c13313050006236800707021c7c38e8b8117762f040008c0e8703001c1c0849c8b6b04cc4c8459788da270a24ec027000e2d5c24f43818c6618d4023899112fa0724236897f093a1894281837d0cfd0ab62358555000e11bc00e87010e062e045ce869b055a112c1c6849d07d62e8a156c9f5136a16fc1568380827f11ac2aa8007009216d42cb801d0e061a6c09f844b089e27d44b585bf07020a841538c6b13ae146c0be413f804e001c5ab813e8b2f11ac2da8049004e001c2cb81331322260c2258b5708da2e7c09b459788d616d401b8628846f11ac013800706160c545ff841f0b021cfc3a3823702820a640d481a30a36079410280a90b2e24c41fc8952846f0c4418a82cf129208dc61745b58aaa001c2de857318a216d400e898103a625fc01c80a910e916d62aa80071819167e4eb89ef03a61efa2bdc97f0a72262a234c139027d03ce013828b028e2acc079440f981a01021e8c73f17fd0eee4da83b78396275a1dac6390c6a08e611c8c7c82fb00c41e84037804e08bc1ee803681630914303403794aa018c02f8037008e04c425b83a70a7e2ea40038317062212ec0758469049a0be42188435091205f4281886b0162275216ac57b0a4d088631c86330b3d05f625e84b10a7205f420a41bf897a12c42078bb7081906ce13387c50f25001e3d38027000e08bc0ef81b309b627ea0d9c00703be009c1178867009206cc1dc81a113d906ce3d3800703be009c11781a90a8a068c1888867008a12dc0238175097a12c4102841503660eec5098959131225041fc81be8367136c4f6400790ce01143d383b5000e06cc11084df05aa14fc5d485b5076e255c20f8a0a8b6b254c20f89f089bf1fdc5ba42d589be21a2110c0070f4e088429f854b09be27ea110c7a703662eb40038027076a12f425881a7040a213a0d9c7a710ce001c1888317008a012412186350b7206cc4fc8955083a27fa0d9c311062e090c31a85b90366255c10fc41912b906ce31a85b9083e106c5054007876a001c03141a1936a07244e440078622219c022804700921e9c31c83170c6e0c540038955136e26140d089fb0a7e1eb429382431396159411082d514060ab43ef41a190ce1e9c02489b703960682003c3c1000d06863d383b5096212ec26d8529082e0e245c5400790ce01140238049006e1e9c0d087ad12b226ec4c485b5043e001c17c89dc800f158409882a303661b145fc816f000d16d64c489bb062212dc31c8635062a12ec43b85b504ba15ac17a82d5143212244ee8475054a201243bc959083e28523d6c867009201141da831706160c4429f8ba9049a10d4551825c8343219c1888045096e011c02487a7062e12ec12181a10f5a15942b1848905f221ac4e8841f129d21ae188831505aa21ac43ac98d083e2522435c86b129a071c4a8486b90d626cc4e189bf08ea0a9c11288a490d7107c0e389e08f5b0c4418b8243096e05d44ac89cf131221ac17a816f0f5921ae4dd81c713b90686188831710ce011402482430c7218dc293853f0342273c59e8b8490d327b41db8a0690cf0ed45b9485f945a105a428c3c9077a27ea427c41316ea213c1e183b913f1213e4f483bd13d5212e18b830b034606a42a282188fef12f4258885d0302104a3dfc53913911e9e1da8bec8d1b0f0c50345cf8a7e1a322bac6390c6e15d22cac7470b9e1652370c6350b651a9e225890688b300c422c468d8c7218dc652460d805a08145f04607844622b21c8c3f9072114e631c86330a7117ee31c855d8c6a2ee229cc207190d14c615689808a530f044ec451d878e) (ReplayFast.packedGroup 6 0x2540d281a30162152409f8944834b093c2d583170622092415b88af044a11aa096c24f009616ac18b830b062212c409681a304920adc0e489b4834701bc5ea805d0032033c59d412d849e163418b830b043224ec1fb81f1113502be0138317096e0c4422c81a90a3601bc02e8bcf01561cdc61d406980821544295804b004e00742c08427037e001c0d2851b0a9201a405789f317fe1cfc3a18b9d00ba04c420e89530c1a24ec1fb83b308ce165424f40af800e007421381bf034a152403480410aa202bc003801d027e12ec258845b07e614ac0138427037e0c543a38b8118521d7c36c81e5128a25dc0d1812d01e6212404b413f827e1252034c4b1097627244e983f300d106960208027003a16ac21381bf062218d42ba81a7016208144e48b6907e624742d688ae8163009c0d381e50a56007400380b112760fdc5ff8741185102c601381a703ca1544295801d000e0fcc6148747015f1cfc5364041804e00742c0800713da14cc1f98041139e02c40d3819303ca02bc4a040b18a92285c00e89ed07e6109c0df84b1097601a2020c9ed003a109c0df84b1097601042a48a1700d3116c22589128083007421381bf049e16ac18885750d0a26ec5b48037844622ba00ec001003a00dc034804113f501a629f85cf07ba2ea409c89fe806f01a400e8001006e01044ff89d903a6072c0d24037808200dc2958001000e02c45c0873f0af2154c23d85bd140506964e583b5136d01a600e8069006e14ac0008007096212ec02089e913962ffc39f8b8117a203fc36c893d12da08142af8bf105262804139844b0a2a0e342c9889c827f2e041e84139804e16ac0038317062210dc63189b712aa093411387e280d300740208068816300044f48007096212ec1c48a01150625b422d80f280d3000401b80070a5627a404a893d005a160425b84b10c6a12ec0e981c913b226dc2de83890266280c50089850912116c2df8471089624842fa8558806f0004003804113d227f42a28539139601a44fd8027035209cc0e989d907120a2c500803712d901a629c85451396001c18b831107ba216c5d489b7016227fa020c3d317d9007631c8633037e04fc02089eb000227e42e78a070a5e001c00e89db00d2282c5ff873f170203fc49f8205010b074c4e64069800227e42e78a07003a04e44ed401d800227e42e78a07003a28344f5852f000e01a44dc8b7f18820a8415d8987141e01c62df85530af21cf43aa807080d300044fc804113d6173c503852f000e01a439f8b8101fe24fc10281c9139901a62ab8578803b00044fc85cf140e18dc31985490abe15d400e89b90396276a020c00113f2173c50381bf000e0c2c18a8041127e02145048069141a157c0d28c890b8901a64f5852f01fe2e0439f806913b62ffc505813983a6072c4e680391371021631c8633182d01a64f583f900d217344f584b10c6612ec22d844b122901a64f5852f01fe2e0439f863d1422186450785530af1010600089f90b9e281c4f58007005a2fc40d382730a922834020828b006e25ba020c00113f2173c50381bf027100de2978a830d1e2e0428b8aac8003001c00081bf042e00dc0208a070aaa14bc1108a0d010a01a411b893f17e204e4145875d12dd04e601681a717e20c2c18a89db0a32074c4e68139025908de00081bf042e00dc0208a07044228340428a090aaa001c297875101fd02160038bb70a8a081c4e681d30392276c4dc80270b7a05f44258a0f046e25ba034c1e5042e000401b8041140e14bc0038a0900d2282c2c0828f006e00045048041140e01a45058581037e085c1108a0d0a5e15540038205139a074c0e489db137216f450785bf17fe1ce439f4069806e000410b8041140e14bc2aa800700d224fc10289cd03a607244ed89b90b7a15bc5078457081e261a034c037000228240f282170082281c29783a7000e007c1fc80ff0df21a74156895700d20212110c52f000e18e431a854905aa27341038193141224fc1fc80ff0df21d2417f81e51852282c11c89b90396088217fc5490d090b560e982218712276a020c001037e14fc110853f006e085c00081bf074e001c31c86371412010450585270aca15a450784a105aa24fc17f8459083e255a16ac53301fe1bd45dd8c0e851f24fc1fc80af96fa03fa020c6390ac61b8201bc6390c6a0b545bd821708220fcc1fa803714262edc4a04037815e0b5410b841107ea0a3c0208bb7006d010616a80af042e10441fa8040815f085c20883f307ea00040df8207128618340574411800206fc1d38007082114d631c8317062218d42d985b90ade090a020c28f08361554003895b08d6253c2b781d312a216f422b895f12921a1c020428f80020e9c050849d005a0a3a24ec937039224d2235c959129e07244a64459808a009c2588bd516a2167216ac4190002085c0df80070c7218dc0638a1d07e6116450a853f05aa240a22cc217083200040df80c7143a0fcc1d380070aee10461ef89028777081409681a316a2025a11bc27318bd085e00089eb042e08dc4f6853f072318e431b83818ac6149a103c6390c66151410385a6855b009c147c045176908de00089eb096e0c4420c841b13e2254c05089b5039607244eb89c9004e1b9c5ec8b96842f10644f8413f995e2822096c205025904e606d809681ff007c1c840c78c72))))) (q (q (q (ReplayFast.packedGroup 6 0x4e40e18aec80cb2aec032413d95720bec33c8abc827700044cd844b135904e657481c5160904de5b18a908083095c02041338cf20bc2096c3610ce6295a07fc66b18d103ce1b6824a81c7179433c821c81970d94088838e818f17ac61340b18336095454e40af86da2d2a050c36d186902561908a30810b0c9c5ac8a4080e30d7c53440618bde18b202ec35f0b7501061ae8bc48073135c28740378c2201e201ac3691695007e2558b3a803b1ad4254400b8a36168a003c007077a0f24545816f14c1001e003816f14c60f0452f4007951a0f04544400587b614f45d440018002002c00f803713b6001422483e90fee273400381d3140d001e00f800b0002001422483e90fee273401b89db093615a40e389b8800b007c005803713b6000424d854f03be09cc00384b706220c5425d8005140e173c2b2856913f2283c23f82cd08d2032c4c38bd712dd001600f800b006e276c000849b000e00742af896f027a0014505856d0ade15ac4fc84a1026e283a002c00b003e00dc4ed80850016007c01b89db003a157c4b7813d0002077c13980070302217449f8a0917fe1cfc3518004803b007c005803713b6000424d81df04e6001c506852d006a282c01c8bff03a6007450440398016007c000849b03be09cc506852d006e276c39f8bd10bae16fc5078573039626e201bc00b003e00040ef854b096212ec146817d141a117c4b7844f05f204ec43140358ada15bc2b589f909420184507401f8002077c25884bb07b2217c031401d90ba2732005c01d0082000424d801f001615cc01a885d0141002e00f800b003a15dc01c8000806b26f40e589de803f007c005c4b70002152c24384bb0936002c2b9847f003a109c1f487f70c7218dc5e38035006e247c02e89d103a627841c4817d1446113c4ba405d896e00042a584870976126c005857308fe007421383e90fee18e431b8bc70c6a00d401b892903be12c431984191396280c0e9865313b2281417b80438a1a19fa01bc03703a6010c20c89d9140611c40998984808727fc2368a24806f272c23689d48017109c00083e90fee152c24380370016000400e80370a96121c0e4805d136d00de000854b093615ac21383e90fee00742bb803700e202542af817d0c5100de25b80010a96121c25d849b0ad611fc21383e90fee00740ef8273000e010c1c48037015d01c6000842707d21fdc00e844f00e20e24050c0a1015f271c0e589b0814307240e989b2812b259c0e4896480e3274c0e489c08087010c01b89d2808714b401b89cb1362275402180618b7e303c5e985d6806f247c0e48597136d007602080010936077c2a58195096e0c4425884bb014200dc1ed8a1313f62edc42e894100c20e240be8201142e117c4b8844f003a01c42b58a1908fe11b40ac888080e326ec4e783170622091450a8223116100764fd86390c6e0072030c001006e0f6c0208a1310ba273c05089fb0a9618e431b89dd038e26ec00ecbc7003900de05084270002126c0ef8035000e0c4418a841709be00dc03089fb13b215942b48a03059a26dc15288dc80c302540718061008a14d4038409586160c542f58298806f000420b8b750a9612ec1c4803680bb10644df4041800206542c683170616010410c809500ba14d204ac001032a163418b830b0082086404a807100bb00040ef8035062a12ec02e4095814202544ff40a180020f3c5f64095808216340008195062e0c2c10c8001012a0f3c0ef8035062a12ec20e895500bb01140378bcf00ba1d4c0ad8c4b017502565f6813880e3106c10f4041884e000426f83db084e12dc258850d0002077c0c084270fee0fa4341849b061612dc1888315003e21045d3860b0c1216742f0804502ea06ca01ccba703bd00de0be8ad4803f00042a58035096212ec1c3401d88322852005c9cb08322742000c01d084e06fc00083170616002c29f85cf004e1a24117801f00e208641c889ff08b2025200fc00b0002173c34481e513d214fc00e8427037e001c103819313fa24f429983f301fe1be43a486390c6e30a41c089fe801700740008007006e27a403889fd001624f400f80b08017002c013801d084e06fc25883ba801700044fd89cb00720004003801d13d227ec03889fd1396002c49e8427037e012402089ff015e025620e89548083028429a400b8a5e0254005803913fe02844aa4039839226da01bc039006e010403886390aba2872038c01d084e06fc0634041803a109c0df804113de15141038575034101060038551003a14bc2bc873f17021d7c0258027084e06fc0208bb70a8a081c2ba849c80830c2c2588943034610744ad40378072007421381bf0c720c5c31b8311142627b45db8545040e25042ba8527139e0fd44dd856d142a091401b4039803a109c0df86390c6e12c425d8041007227b450a83f30ada149c2a48a1708b6112c21384b7096214342838910807304b44f886370c7215b4293854913e614ac00384b10976116c01c89b50aae15e43a18b9d076e007400380f312d6141c227813b094500e631b86390ada149c2a489f30a56012c0038b7f00720a8409f8c41170e260c03889f4827f27240e989d6825b00741f9801d084e06fc25b84b10a1a141c41240b18a0e10b2034ca6d0e7e2e0424a4041803a109c0df8007061612c4013804b008214ac034812d07e6) (ReplayFast.packedGroup 6 0xbe40a440ef89f605ea059c4fb0e621a040bc409b89ee00e201fc4f909aa0aac01f82a88133135c547406380b6016400c405780de00ac340404396820c140b4403f8ad62e0c2c180f6806701441d6402d8b8611542f74021805a08341488ae0800b06843b24001903e010c00280210002301c29440018782000460381d1133d00860028043004200044cc81cb132900860e881c5136500160218021096e12ec01980630c3a185c059803f00ae084424183d501de040440f83bd07720264002809a8203280413b89d881df00044cf881f077a0ee400d899b000b0e84002403f808600cc03180210c3a185c0598001062a0c2c14b84b7096212ec077853d00520f341d1847f08be084408280050202318c001400580520014000831706160c4401f8c6304362e82080c4b7062212ec23f8315059a12c42868100820b12dc18884b10c3a12ec29e80290746117c1088617079a11fc18a80b3059a0004185829707ae143463180030203040445d88b7092222e2080c101136614c44f241018386270c153897c81df0c5401980210c2e010c30e80b300020c2c14b84b10976116c466813b01de112c4f181c3138103be4eb81c3136902ce000831506160a5c18b84bd096e0c442588633097615a46498c6b0e9a15fc10d82cf0a7a084422d841500ae1c6c05989ef128603bc2258a1e81df22444388081118d02ce46988930b26232204dc9db04ee283204cc9d704ee27ca031c03300860084000830b062a018c30e829680c700cc01080430ff2187402b80250c2e069430e8311096e0c5425d82cf09060f5402a84bb096e120c18a8311059e018c185837f0002026c04c897b132a1d841b9875b11ad026e25d84b709060c5418882cf130226cc53f89e4813312ec25b848304ee263c4e08a2706e60a8c23888d680c700044e3899704ee274a02bc00100ae26644d6827912c5015e5e1827704f625a202ac56918d500ce031804300ae281c00089a913ba0c2c25b831109620c540198141052a25c459d850d04ea141c461887310a2056402a89411432324c4dd82cd054a22ea019c4b7103e010c02b8a07000226a44ee830b09620c5434689ed0a1a05242838033052e285c13b88d080af0004185831500ae012c04d8099052a037c02f409b809600044d489dd04ea30fc4b84099861612c425d809b028225c459d809913da117422688cc813730fc0a4405793f600044d489dd061612c418a84bb00ae050414a8971167609d404c89ed08ba0ee422688c0813325c400089a9062e0c2c01483a101de284c2028941043605640f9886c80af27ec00089a913ba0c2c25b8311062a12ec4c484810292207c2378025077224b44f682cb137600cc1518297142e09dc45c40438042000425b84b10976026402189a900ae27ec0318101028e2624240861f05f225c42378a1708be09ec22788ca80af008408285fb01360df408080570165026e0218099000226a44e78c070135041625b84bb053e15c43938101090502ce18b8311175d01a60db85b2808701a40e28043103e0f041e380b30092018c0a2819700ae136a059c9b7020a26d2034c81f00020f041e3899f020a266a021c021013201a40598043139e00044cb81c5136102ce010809900d2207c0218c070165010e25b84b10c6618d41be80428167273c4e683bf139501a6034881e8137073c0594069813201a404d804b009207040b54069980201a20b5c9bb136e0efc4dc40ef896212ec1cf4057896e12ec2de848300ad026e000801b13520f2440f40698132026c0348317049e0c2c00082131352324c059c1c1137501a604c809b13da281c1e18099013627b40348639096218cc25d85a10a82080c3538a16813700040c0809b078a12dc258850d1039026e00081cf133501a604c806913da1474000899b13de07bc18b824f0616085444c4069896212f420680990002026c059854d01de05ac0348181839e006a034c16b00020f140e78069135905ae0008317049e0c2c10a89a9140e07bc1f9889a81df18e431b854f0a4d02ce30f8020813700044d581cf142502663118021800226bc05980ef140a05ac50d81a712f206fc4fb85370772008437a8bbb013627140d98098813702cc0778a0502d6286c0d38979037e27dc1dc844d097612c422e809b035216f44c98181120906fe0b58a1b0a7a069c05984b1097600a451983a28367186c2368a2a835312dc25d809b090105ae0d480ef140a28ac23683c1097612dc23f8001135e0c2c25881a7038a25e44e28c93128e05ac0ac887a835302cc00089af038a16f44e240ef800226bc0d48a1b038a03ba0d4c1a712f202cc00089af061612c418a84bb0ace1884514829d04f606a44fb846308a223320d4c6390c6e14f429340ef980e2712059c0ef13ce00044d78317097a0c2c2588315034e31cc0e18979052a271413a8c9300921d344a381971442086c20a80b313ed0696023846481df000463980ef13ce00044d781a5038627120d2cc930e9a0692077ca1101de0f0c4fb40ef942206a401483bd01de28120d4c3c91435069e00089af034e279c0e18ccf1389069e0a38062834b28845088001135e0c5c25e830b0962104c4a3821b07ee07cc44b41a38f0623c447a848f10ad06863b980cc830311d4515417d8cca1b9209fc67917f504e638c8139039a073c0e08aee8273)) (q (ReplayFast.packedGroup 6 0xb12148c11309fe0a421cdc66d01e5030606087ab0f2202fc3fa43818852209a10cc2e505be1fba035c5ef0c5100c610c806b00622f321b3c2710a4606f208ccc3d180e04621a7c799093220c21a4c349058508f6256823c869326745aa42ff869a0d5c45042c5887a1ccc162839b19a50bb652088f2821b045c0864285861e31e45e6411d89fe0da45a08179023a313a0a1c1830f61010e142818300861ec2026c2db04c606b4157404380860a0c026838f02850a1602187c68097012c242410d821a0062026c043050601340a1820104560762026c043009a0a0e3e38233830e1e52026c143070201340a183b1105a1fa40a18201045608ca125c10d019e0522119c8390ff2051e0a3883a845719e451b41438086041640a805783121f1a026c0db046a2a040438019022e03da021c15109fe048c1db833d011e010c1b481d7168205e4051805716da022c63b8163049600c4258821b06321b041814043876e0cf402182ad06be04143318383009a050c0ecc83b0243199441c4105820a080441d410580ba027404787e9104e01461ab82ec809b13fc1af8179023a31e40a88c77179a31745bc838b09620a0a021c0510086198c40a81910cd203cc3cc404380a20edc047833d024613fc0a8810503221e1c3c7878b0982010c04e82ff0f3218d41b6829f041231e43cb81210f12013462e84e708520f840b1828503b2163465b87650e16108c2d5823282430db409d8791053e0d9c3cb404382461e2c19e84ff168205dc021830f023a04843c8822b00322ddc0458c770f2e058c3c485d1017a098c16c89a285ff0d2404782ff0f1d039e19e84dd0496039c59d4105867a13fc3c6810510320db409d87ae820b1e341e1809d0fc2048c3ff834f011e194408243c382461ffc27f8b4102ee010c187881104562db45bb8c77102e030c3f8422b810e0554257824a81870b7406140439826010a028c509076e0aec04780510be207f45a68123054e02745a58345061e02bc082822b010e3262115c33d16e208ac1278908845708ac40587ed10621ff45de883c845713a432b877b0efe1b3c34c83c30fba1fbc0d685ad04550f0e18e83bf85ca0de2082c7e110320bb4407405183fa2d340898485020a2fd402884ad003201bc12543b7876e0da45a580e2877b063c3d843b7876e29140918b4d013a02bc1de879f0f4a1e8c3da8253035a19a41dc43bd876e0eee0c78814877316b45a280cc876f307c071c7b1016b06343ca400996ee138c39686330cf2083c0718009196202d438343b58b961442175c44105d50ece5b38270875f0da40eb833d03fa007c05b8c4f02b6110c5a0401f8212033c00f43a3865e2a8a1cfc51f0c950006269850b085e0002075c62701d618b21c9c30518b90e46031843083fb0cf40fe438f85f6162a1c6c6b714810e262db8660870f036c0a4438181b2022c1c540b389ae02ca1bfc4c90ba21912015c33900550df6627863e86e7098c158412598ce0494656827086c319cc1c241b986c219cc5344053952a06e40298706853b135414e426d86d230440c0402b89ae1a7c59d802b06ca09b4037873080af2b3402b8b7086cf174413182d9134602f462e8162862f164c37283158d7e0fea188c09d05f90bfe04e82ed8b5a10a438742eb81ae2e3216ac67d05e10ad615981cb05690b1630485ff0a4d070608981c085570d7c27f82ab00b90afe08a808c81cf0584073804300ae3054028828a82eb13fc5b68174811b022404680188577059c1828b4a856f1c5c229404389fe10f426e814f02ee2d040218b6d0622306a156c4ff00ba0d7c5b88acd0557015c0bc42a78226036c07b420b8dca09445a940d5888a047406a870483ff059c65c8add060e02245f9815b00320c14022815c816f0da4627815c801300241af8333029e294410581ff04b20c6405b8c4e854b2e4432442a386660d7c09d429f84122dc4566805715350a7633b8c1c853319f401c4297971e00641ce845c8003000425f40b3867a10240438b3b011602ca149c4310bf10a465fa84810c120a7a147c35d15450a362698b94807f0d9c01f428b89fe211213bc34109c62d82136c4fb023605e212ac3410f35092e19e81688473098c5244237861a2d7a119c6050cc108be1ab8b4882e72dfc11940a7858a0afc18c4091802e32c200fc01f02f101360268091014d02ae1ee8b98812302ac0b98cc28023024464f400d80220034095422582c21612109c2ed042501c6197807084470b74301411985e60462082c4ff020908861988c96843f0d5436642178ae6310a10ac3631845084e1b18c18842313b435d420d829a11ca103c32d158d081613683ae84030d84339824a832b317456e40c78eea0654063403f8cde00fa0f9c1ad14e107c61318cc083df199439040c384c6030a07fc4c301fd07962d6809f0ef9074e3bb80cc839f020451a41cd94ea29ec13b8a6a838f19c407941b38bee06ca041c14d09e6071a033c0670105046608c85d28393131c0e3c3e10815070627e8caa837f10bc28841b384c62f6a0d4c42b103d069e1c987d6834b09941758298834318bc264865c83030da439840a18a020282059c36901650266338809882d713dc33b850e82b300143724147800a2902080c33309ae1a7c0808b3a82772d0463c8c14820b111408e8482820308b402b8be681ef) (q (ReplayFast.packedGroup 6 0x119c06840f78286036c1c580ed027e069c03d85a516a212ac25682f7065e05b41ae8bcb034a03442ef8065049e03dc1898bfd02e609342d5883b15221ddc36487d703ea066414d861d038504fe0c4818702da04fc0fd81db15ae1d3c02e8853091608a20fdc13f0415069606d8339029e09941b181fb0349034617c80db071603b464a801701a204bc1a5426985f209a430282c70b6216bc61583cf191a18a2130c1bd048d094612f8c4483d717740f54231968207745ef41eb8bd207ac615807884272d1c60441fb823e084a0f5c5e90bba18440f541f9872e3112049cc470126091a0f5cc2b0cc1024e1218b6716ca15b4049417583ba206a06ac36901aa07ec627863f02e907663a78176805300a441a4105967e07aa014c1050fd2001411887c703060d540a683eb00520bd4197804304021ec456b80db1502076403d883b10721f5c31881d50dca0cac2c981f8846308c4119882701da050a119c233046300143e341f98eca1db414486cb04c231840fc422985462152105c1890415041600281048417060c43c41db8d5a03b43dc40058fd200143fc416382a207f419e801f0e6e31e45f782850462058c18c86610c8e0c0a092c3310a02328c2f68673057214041b6863502a22eac0ed812481972f94383406d8f1206343d04005819601b4171800480db01b40d980ca80db032c280836d02a22a6c1048c79055a32b4105812b00da0ce4522420b80ba16a452240cb8416001441d82510196014c1af8a97183e20d459e824f0b720d5c33188070b5a03342fb81ad0ef21dec1dc8b030dba1b3c04e861704521c1c57e830101f20ad2002c005102909461af82591679082e00280b5102a1e5419782a30f621d3c1058835045f123c416421980ba082e270872d055605a20d8c4bd036105de245886281171dcc45a8721114d001614b818f000a022c3ee8ad70f3d022e002818f052e022c3d0829f14961ff43fa85ad02ee1f340fbc04301fd05de33484e904a20754117809d02b32d3407fc48b1069022e56b83bc800b063c14b80050fba1e7c153874f106a122c3f34005852e00143fc818f01161ec2050c25305be0dda002c18f052e00143fd87cd0f4219ac07f87fd18b602843f98219041502861048109153602bc280863502a213840ff80a100ef01dc25f84470a4614942fe838881ff075412887fb0cd603fc0ac87f281ff13a43fd866b0b5a08bc04e8b4d106a122c0ff87f4800b0a5c1b882f9000a0ef40768a8116a232d42558c5d150201ec076830d06da212441e87db0f0220ac2e681f6800b0a5c07f800516a212ac19c8a8105f2317418685de800b063c33487b30f3a00143d440ff8cd213a40c7837101da1ecc3ce825103aa05dc41a80cd0eee1d9c07f85cd09161eac6128311892220320bbc3111699032e19b82f902a20d9413280cb18ca319c610408b81b62a04601808b010e12ac0ad8c9902ed0a5e0c88794850f06443c4427994e609d413c8aa515c22c420f5c3550e49074613183230dde0744369827c83d3136414b41d18c5e1bb437782890ece07aa09bc35909ea05343178659026e1ddc0f4864e838b2e9428d8b6e81770c1c05d41c3838a0a1c0e881c315f50a1e56f81cb153107165938ab1038a2bc201dc287007509ae13580d3129504fe17b83350baa179409f429185222d321efc36518150dde1a686f086eb098c16c8cc081bf0ddc1ba8b0681a30994648401981a2037c00c429989ee0a621eec70d08450f6e26a867b0df9032621e84d109f605ec0c080a3023a2e4406482a485fb075412882fc813f075412884f50b5a027a00ec14b0dd610e400e43d989f61c4a1ebc30903ba30e21eac33d02750e6e06688a8872f077400c41e3865e0bc209fc1e3027d0ab6280836d18ae2a6a151c05d0267124c41a4091866a04ca02ec82700531e54281828300520174151866301222912151c66301e624aa02ec28300ba0ab41e8405d84020764014c795072e0a0c02e804304020e6c16385ab03222a6c151809d00510c7e18f831d0f990e5e214828300ba04740c680430a0610cc3d88b770b4a069c59a86f30cfd0d3e42381870f8d0a8e6628816844f066c5374121872e118202ec22704020172071c593062900a6014876480bb0174413409f813e08ba02ec7e9044e038c141805d09fe0a8c1a7405d855a048402e809d00a10f460c687b0878b0d5c3188ada878720e437287d680531c2c01441e3861a078a000c663000100265f48008805310a40144387864a0f121a5c2f5070d03ee1a980fa83730d2c1e141b3865e06e2016c547005903ee07d81b2879b10a44754227879a06240c88227108d082e190820a879b089c42c81871111089e091822681232dc41a084e30bb21ca40218090835f10ec0d74227844e010c0078be1148a2dc41e64005800a05f21e7c2690bd2149a0f0c3e703c1089e356804315360e046178226879b140c219825b07020f32113c5b90a0610cc12d8b8514b22bac58682270fd10f362d28b85034e2c2a118c5c9046100a62738842804b00a4012845c874b0f7c01483a4879312ac25a8414878f148c2bf43b383ae193402f802718d901862e0806080830d74198851300820ecc5b38b65023e2f1a1d9c35d03ae3114289801507650f1613180bf19650f0e1a68347110d0ede27383e108521082162ccbd0c12) (ReplayFast.packedGroup 6 0x30c2087c19b0fa9042e16d837282072fc4357816480770dbc01d404d86aa013207fc10b149d03de03083c70bdd03a61cd88ec81c3098c07440d5899208e205bc31d016d034e199821881a313ec1ea405184e608ca020c1310545006e12b80408023014400d83b10021006e3eb882d0022034c06a8051066600a406885d114821dac354848b106a29dc0cd80b1100e141c61e83d30035035641c813d00a1034e24b881e8023004405cc1430f8d02c6191819b016102de1a3859a81630b6c13e40a5880a1172040c305194d014640a801100ad00f6085826a806f0b94058403384f22c1a008c033006e2a6c2808081001e0014104803d00a2307c62d80290a0610cc1c082fb0ce60ae40088b250356006c5eb86e2810300cc06a803780660db42808051006e065409f40378066014401b80dd18622b7401780b6806f014401981c10102029402880a3171e00cc1b688350622016c031815b04be2fcc135826f06260dac61d8037024230aa05bc461006f00dc650866081032a6c019403d806600f4028850302a218d4280836d18f208240848081087e12e417d867305720354008847d18ba312201ec051006614041b6803d15ba007c62e4037994200da01ec0d3006600f401480b7068608241b6863502a202e462c40d3807a02dc014834300660db4280863500a2140c1048151021e042405c8081023e0c6425c81dd171e056c1ce84610a82008c624403d816e00cc02880290a06034c330834306da18d40a881c50c8e00f40708735195a316c13840e18222326a01ec319036200f462440d3806619840288ca101da30c205bc0330b320142040c4d9097e0f940f440338066020460f8834810302040288033106a0aec05b83cd0852063c3d440b781020144019883509fe044c60285f1087a12041d3883b09d22d3404e8b4b006a0d1432b877b0d2a10942d683b70fc902060288033106a13640a884ff022610f42408c05058a18e41f1847880eb098c16c8c70806701d40288add00f6292c01981a7104e0c541e140758f6200cc09f835f157216941c085030866025c0d38a3f104e02043eb403380a207fc03a8b5d00661cdc25a84b305de04441af805109b2140c55c80e1016e034a03ac075100d00ce03a87b1031e1ffc1b2811102e6014428182f301c202dc5c2825b01ee178c01940d397d6011462482030b42148412c81bb06a101d615080510052140c09f82fb01c2034c03a8ae104b2014c3a5861d027101d63d880d3000a0c9409f835f18aa140c02882fb01c22ae426282a102a200a407f870702f205246568beb096612dc05e804503d231246698075073e0af41d0839504e206a418c801b166e05641bd815f006612440f687d281ff034c002826301f220ec16d8c7081a7140c028813f05f603841af82a108ce00a405b810f0212056c62781dd02ea2d0403d84b3096e034c2ed80ff02ba07e41af850300a20bec07080b70212313c5a084b306f6040c0a08b8c82bb085c30740d385f60d7c02887b1098a0a840a8802915aa334c05e839501a6245c18d815f02b31ac43b987211075034e075837b01a504fe1dd87b08067119c2818c5502f205742598beb19a631241ca8403035200cc542846f1611040e2338503086a06a43b18b3308da2ce2069c31906ce32a205bc0b701a60522070c0e1073a016c21a80230ded03fe1b481510212056c6278589046103b6070839d08c103a616d8102818f10f414840af863a031a028c82d015e014203ccbbd100d014641680ed01d203fc09f848b106a01e45a68b4b060a30dc256809d0246307c17f800509d22fd42f886570eee1d9c52087eb00a220a209fc07901d209540ac40ff806a03fa07bc5b9170a096c33f8b13017716b43f4401f9972007c084837d02b5007e1b480b702f2033c00f84b3017503b607680ff183e2062076c0e900f2122c41a8b4d006a048c12a800506e220f43f68781177a202a074c07909c203fc5a68b4b006a32b4182816901b7011404640d58ce61b1a063c2d906ed01e601487b10296063c0638c5b01aa1f543fa881110060ca45f48263105e18bc62d880315360274339881300f2093c11d85ab01d21f9a06ac0c7015f02bc07f40d180521fe2063c7b1105a063c0a58029091620d40918c1f006a1ffc0b987d10fe21f841e281d280bb0334437402981ee00a4063805d106a0a8c0ec8a44818f29143a7827304661ab428180d5106a068c0c881768053034413980c70e9e066409f80db02fa00a206dc0ed1502325400b80db05f20694134891a833303b45408b51095609cc0028369191d05f624587c2827f031c28380ed15ae03dc281867f0b4a10cc0d38b34818f031c07b82730f7200141b48b4b027d05ce3da818f103103de07b8173065e05f410c88350e9e124c0bb41878ee6060e390880682fb0f4407b879482e703dc068834e81ef03dc1af8b4b018e04fe41a848b105903de06887c681c72fa441c40d182da060c0c3818901a2038c41f81db0e9e05ca071c0f701c605b40688189027e2a0403d81db062e203a09fc0d10312225207bc0d1027e062447e40e38312060c43c80d1836606240b680d101ee076c3a780e302e701743c140e381ee034409f8173150201ec0b681db0312205c40787d101c605f20b9c189103103de0c4818310f203460b68283028605b413980f70052)))) (q (q (ReplayFast.packedGroup 6 0xbcc06e8023007e2e4c12f85a5034e0cec01940078012001c0478cb900a2019e12f8c6305e6024404a4051801e001c65c808f00a219dc33182f300120d8c38884d7051a10bc04584b5047e0774044881b0d3e0274183825f102a00de033803700d201ce3bb8767148220b2034c82d071a1aaa01bc0370f6d019e01b87d8800f003c33b87110132135c0048067000e0f5c12f8b5b05e60d8c048824304922d9c5b2873b0bde18a4164814901b2017a003c06708620144276800f0cee198c179800906c61c44233833d03ae26940da811505a217c430b82d307660114127824d0b5619543bb877f0ece1a64003831d069a0efa003c2ed1116001c474406780a213b4007800906c6026426b8467029e010c1eb80670e561a7c067830706360c2c031825f00d2084c17982810e222e6c03186770b4a198c1b181a7102a01cc28684b3107201e404380930afa18a42f88a430eee1d9c5208643099a208a049c2f306c608540f0824102820b2a043c601040901e630e83a480e7142c25f85c70d160b3a034c36302aa090c124858700d1019e00784d700120bcc02183d70cee014433183630e220264233814f002e32545e7810304be013c12180930b562d9c0398b65178e111c2f78639097e142c004836304be090c2d284ed08ce053c0d38815069a19643bb876700f2058416080a700ce043c520883880f30734001827b04ea2ca2021c9a50812021c0214051801e0144179809909ae01e204accb900bd02461b181b518660a02045c28d00c612cc06780fe8107003c04c883a80f3040c12f8077903200dc3ed405185e60024388809908ce2694204808f03fa021c00a811505a2018c631861705a610c43e58007104101060a783d7192a30dc18c830306ce2d9c11b4011864e0de404a84a703a100260078ad900121fe2006cc750c810026004800f0e22040426b8011001a307404c80410cc62e1402980dd115622cc05788a2801b004400784d700121c440068c1d0132198c520808b0ec9004600784d70012040438884670022014403b8079183a198c5c2805301ba249405788e080f301dc0288009001a003c26b81010e2230743318b8500f101de004800f020201dc02980dd11e501de00784d700123074331805108ce0034008810109f629043b28773112a123403b828d11cd01de2dc8b8504b618ec2d280e90b26206405d8b0e80db0c1461b405389ae13ec395839316750146004800f008317e44d28409010e0104021c01500c50106047843080230824084836d153618d426b84fb029e317461a8add00ed00360078009053a20e2004c7c70fd20024008800f0132014402080090022003c5c9837104b62e1406e872b013218ec2338043007e20ec04f800c807f037401f872a808709cc2d281a7002e2f8c64a8a5b02de2a1c09782f3004600ca01fc2f3007d010600880090082014402187e880a3199c41d4043808220b40a380088083001404c8836807f00f415f8148807713242e883ef07e20adc1bf40298992174438a87670342114c1f6837e80231f1c3f4814d001e0024193881506662a7c33e8691002220ec05d800d03aa084440340118e46033c350808f010e018c3e040099072002400787c706821a7c03d8a4b029a13bc00886310cee29442c683b50a22109c416882708720722008cacd06821a7c3198371029e004433b821d14a2026401d4011868200fc41d400f800a20da006c1e50f9d0026004801110710026004800d011e2e1412d80ad0f7a19442dc87e101762972006c009001a23f44448b71149619dc528858d00f618c4408880f0872131c288842701050026004800f00120046115813c801f04b44974009800a002400689a711fd003600288f8801323ec04c8900800b001414b8005031e04843d84005800a02d400440058a12004406587e900522054284800d00220024021883500a200140ab80410b5a03840078806805300a40044051801202e40c681570a121e5c1338a45066a0d7c02886790baa083c1c2806d14ce034a028c18d0f0e01440ab8a4504ce142433c8091041e1e2c07880c100a607ca065c38f102902e6004881501c600a60ab80b880131ec400480291029017616d81f080530a0c014883509261e52004c509002220541c7881500120484437800d00ba02e400285090022010c41a880703de17dc3bc86dd0215017605c850900ba003e177850900220f7c1898737095612cc5ae8cad001e0444002832704e60cc426187770ece190432185cd0b1a052407a80cb08b6077c10d41218a1200445c9882d0a1207dc00840098f6220e440a800905061424115801081a703c43c280c1044d015e16c80d4808314240664029983e034a006c83b024218d4284800d0052015c0a8850106da00141048a9b02f6054c37f8c4f008604ac17c81eb033d0036090800d0a1204c4092804100220a1c090800d0fe10106090800506da14040478043067a0ebc02088350276122c42641258242003409241318f42063c3f841258fe206243dd412182420ef40924121824a015c090829680af015c092c00d102904861b6850104e618d42848011075e058a006c12106c214240088125153608243398201185a0034373412582421424339838500220a0a090c121040204ca090c12102620014139812482630a0c43081218a1200443ca411f833e) (ReplayFast.packedGroup 6 0xdc003883509de009c139865b0b5602ec1c287d7024e066c00e882d007610bc016881f01d618ac1d485e70afe159c568403b8fae055c41381a7012e16940e7402d80361e540078005006e0e143eb80270e5e066c13982fb024e0d745518bb3000e20d4217881f01d606741d4861315562b2416d81cb100e2a4c30580a900590076003883509de009c007801d104e10bc01cc48d103d00de002867d001d001e007800509ee2a84002800f00361e541ed8839004e134441684d3104e29f43eb8331018a19f43978201070a0bc4127883b0fd2201c16d81ad04c6035410386d10d4a087c32982b0800b05b45df881500361e540138273000a001c3eb401b8076003c00d883b153e00f200dc03d0ca200dc41a8027007220e41938273001e053c26b87230d420ccc05e803f0cc60bc4403826305ba123c07d8107105a1b6c36f80d70d861b4c35c84b70a2209fc07e80bb0b9a02741ae801b00821014384403f801e088c403833305a900de0078185102a19f401b800e807b05fc3d84039807200ee0c28814807300e441a820f045d00e6007867b006f13dc0bf80390f61009e3fc816d001e009c01b8ad9177d00de0138815030a1e52013c00f0cfa0cbc17b802707060d743f481b31076078c5d9803709ee1bf4256823d090218241e98756806f00ec4034027801e19f41978037152e1a4433a835d100e20ec3f480270077079441a4027801e19f401b8a9706ba0c3c186872f05ee0cbc0b686fd095e00ec28c8295004e064c282810c8077003c33e8037152e0d7408b82e910722b643d884cf065a1fa407c816d017a006401d815f020a1ac201dc00f0cfa1bf42578a9706ba0c3c03d8504806f003c33e816d0f2a05fc0f187b1013604a2019c6710d8500be33e8070805b12cc1848307050206dc0168ae7080e00f440d81e8805b0c241d5873301ee151c29d83c90c5608946288148804b2d9c5b2873b0bde18ac35e80250502017a010c48f1069007e16e82630ba21da200bc101001d0056051811a8027094c40a400b89ae300a004c4cf0c5e052c062843914821d943b7865f0d2e00ec2654007802e000c41a800f09ee135c28786630132001418f87f90012001c009828d023206e441d880705b2098c3e3882d010a0354264824f170a04dc05e85ab0e56020459d4009801e135c001883517ee109c04c8005002a1fe400b862f09ee143c331831f001610c4004801f0372209c40387c7105a0f841e182d904c605342e88771010a1ba40f38170803f0f4c61e401790720056001883509c605ac0074013800620d45a68b4b006a32b418280db0d3d001e06e8b55087a059c56e8c8b060e02240038145158207a430a804a8017000c41a8b4d00da2d2a004c005000620d40a78b5502ce2b74161839906160ffc016400789ba037421e8add004a0d241258149022e0232002c003106a023c00784d717ee269400980150721000e002800315b220da001c7f9001e0024553800f0132001c00180390a2212cc00585cb037e007c00b883b1072199c017401f89ae03740528adc802f23cc24688e68017003c00184d7183a001c004801707ae007c00780070006005c005881509ae307404c883b006e00fa00fc16715ba0c1464a825f197d002e0048b7114a220cc12a8c950016097c13040178006003c02187c08007001c007809909ae198c00b803301ba2b74024861f029203e441d800300ea201a001c00f0132001c33186770012005c00f803302ce0c6c56e84d701ba01242e6861f0292011c04684410616053c22e840109ca20ec0108bcf08ce101400182eb01f2187430888fd100e098c2fb8721001a31c43bc84a504ea207c3498477078229e2024cad508c212cc202850c8067003c00b86770cc6001c04c883b009e00be004801f007d005e003800f09ae002400b861f00660f5c12f804901ba059c56e8461060a32540178be1188901260078017009219dc3318007013220ec01f804f801e026400386630cee0142024c00909f60da45ec4033801e19dc3318007001202cc5c98033009200fe0278073030500ce00784d7067a2cec05e8b93002e0b5c33b8663000e0264497880701aa249200bc00f0cee198c0038467006600fc1498055010601240278017017a016200bc0170e55016602c82d901aa20b202cc803091a200202ac0dd15ba005e64a872b0292005c097403f801e135c004803307ae19dc3318007013200fc028825f01060d3402d805900ae01742d58055048e01b41224055837a0154291851b0ae601aa02bc4fb04d9014640c804980ae23f201fc16715ba016c1828c9517c20942019c00f0cee198c003809909ae0024059833d134a2e4c59d80bd0092011402881b9007e01742d58247049e00ca02ec4ed0cb201cc0274051801e2e4c00480b30cee198c003809911fe014402bc2ed030e1d92028c8db00ba222a027c80906ea1f2201fc83d100e015c4924033815e201a003c00f09ae001c01c8511096600cc06e803f17262b7422e8c95032d00ce0078007001200cc0478cb9037e019a01bc667107100ce0078007007212d428882f300120d8c388809909ae1f0402183d70066040c12f804f0e561a7c067830700c6055404e881504be16940d3807701be00da027c2f306c632540278b6501560182019c00906c620cc12f8276800f003c33b800715ba)) (q (ReplayFast.packedGroup 5 0x28c02b8b8f01da11841cc84308007000441a8007102a003c00287c709f6000c3ca800b0ff2123c416803310760d342768223100e0d943988c7902f2004432c80bb0146005401182a48023000441a80030f2a002c3fc848f105a00143e3800f09f600cc41d8223100e0d940688007102a0d3417383210efe1a6419d83788017000441a80030f2a1d3c11740018002002c3d8400180021fe400780050f8e071c41d8007102a062c3ca82f9169600d40898b4d046a052418287e9013a011400c806f09e2033417e87770fae1d9c2a1858d04ba00c2005c0010ff2003c00287c7038e20ec00580e5023a1fa406680050f8e00043fc800f0016039408e87e9000e205400b81c710760d34190877f0d32004c1bc4001800a1f1c0918807001e001c40a82d904c6000441680c301aa32743ca80bd0f6200d40294001801e001c40a80050f8e13ec3618b4f087a000407387b103161e545fa8113018e184414583cb0eb10006003881500222e140004011800a1f1c00780c9006a1ec40c5879480031f5c21e800f000a1f1c27d8b4f0d86001c40a8123100e0b640e3883b069a18ec0a880b700221bbc2e687670eb20f0c41383fd0001005e00287c7001e00ac56c880705c21e52003c0070f2a00143e3800f07b220b400b88070246008200bc01b0ff2003c00287c707b220b42e8867d002e1ec40038795017e0cb4267822d01f218ec16e801f04c60e1c36886d70d4a1b5434b848f099620d407986fd1076134c1a98827034e0acc157858f0b220fe403f807d070a17cc22981af0fd1006e00287c7005e003a003c0050f8e003c1af800707461fe2003c0050f8e005c3d8835f001e19f455183d9183a0cc441684d30fae29f44134005801e006c3ca8005000e1ec400182991069001e00d8795001e0014013814d000e20d42778037004a20e400e84d309a2209c41680c5087229f401487d70db60cc41c286910fd2201c529804c804b001c41a801b0f2a003c0028335004a0a3c3f44025800a003c432883b00361e545578024803b00dc003883500361e54007800505f6293441d801d0662088434887e9004b0794403401d8fae003c01b801b0f2a00142878007106a2ecc31d84cf05f61cbc2138a4d107600ec217881f075218bc01e801d0da212cc013827304b2049c07580650336173418380b1100e0a041d68ad1004a00b201dc037000e20d4002802704e6209c1f0820d0fd20e14093803b0fad00f6007801b0f2a001417d8037000e20d401382730be217dc3158627100e14ec1ad8691060e0cc416687d70ad215fc09381bf0077066c01d401d8ee6003c41d835900361e540028bb305f6) (q (ReplayFast.packedGroup 3 0x13540028c1d0f8d00060078007102a0004333883b067e003c00086630a22003c00287c7000e205400086671076198c04c87b10296209c0e3883509f61b0c4168439153602741b682a90b56109c27583e103420f72000c00b105a003c00287c7000220d427d8003104e0a3401c4003801e00143e38007102a000c3d8818b0f2a1c4440382df000220d4005882d08720d1c267814b064218ec31784eb07c2002425481a10cbe1fe434c87770eca0be41bc8721026a0f0c009883b0b9a047c3f4400b801e00143e38007102a000c3d8818b0f2a1c4440384cf000220d419084fb00662d3c41d800d0b9a02843f4818101de) (ReplayFast.packedGroup 0 0x8839001e19dc00780011072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19818 : (runProg 6 (evenMask 217) (s19818,get4 s19818 0) p19818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h56 h68 h72 h80 h84 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u81 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u20 := (R (R (R (R (R Z4795 u8 8) u56 56) u72 72) u84 84) u120 120)
  have good : Claims4 f s19818 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4839 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1128,Z6592,Z1128,Z1128⟩,Z1957,(R u124 Z3029 124)⟩,⟨⟨Z267,Z5172,Z267,Z267⟩,⟨Z1335,Z7316,Z1335,Z1335⟩,(R Z2237 u108 108),Z3317⟩,⟨⟨Z534,Z5752,Z534,Z534⟩,⟨(R u29 Z1477 29),Z7626,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2424 109),Z3644⟩,⟨⟨(R u16 Z780 16),Z6252,(R u16 Z780 16),(R u16 Z780 16)⟩,Z1654,(R u49 Z2682 49),(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4867 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1154,Z6688,Z1154,Z1154⟩,(R u39 Z1999 39),(R u124 Z3093 124)⟩,⟨⟨(R Z321 u8 8),Z5521,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1360,Z7504,Z1360,Z1360⟩,(R (R u44 Z2267 44) u60 60),Z3385⟩,⟨⟨Z556,Z5842,Z556,Z556⟩,⟨(R u29 Z1504 29),Z7707,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2511 113),Z3727⟩,⟨⟨Z927,Z6369,Z927,Z927⟩,(R Z1761 u97 97),(R Z2782 u120 120),(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4911,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1193,Z7039,Z1193,Z1193⟩,(R u109 Z2116 109),Z3181⟩,⟨⟨Z472,Z5610,Z472,Z472⟩,⟨Z1401,Z7527,Z1401,Z1401⟩,(R u45 Z2331 45),Z3500⟩,⟨⟨(R u68 Z593 68),Z6080,(R u68 Z593 68),(R u68 Z593 68)⟩,(R u93 Z1536 93),(R u113 Z2553 113),Z3795⟩,⟨⟨(R u20 Z990 20),Z6440,(R u20 Z990 20),(R u20 Z990 20)⟩,(R u44 Z1826 44),(R u113 Z2921 113),(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),Z5024,(R (R u68 Z191 68) u84 84),(R (R u68 Z191 68) u84 84)⟩,⟨Z1254,Z7139,Z1254,Z1254⟩,(R Z2186 u108 108),Z3263⟩,⟨⟨Z500,(R (R Z5689 u56 56) u120 120),Z500,Z500⟩,⟨Z1419,Z7553,Z1419,Z1419⟩,(R u109 Z2364 109),Z3589⟩,⟨⟨Z714,Z6172,Z714,Z714⟩,(R u93 Z1583 93),(R u49 Z2591 49),Z3866⟩,⟨⟨(R u93 Z1088 93),Z6520,(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u45 (R u39 Z1873 39) 45),(R u124 Z2983 124),(R (R Z4815 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4847 u8 8) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1135,Z6612,Z1135,Z1135⟩,Z1968,(R u124 Z3033 124)⟩,⟨⟨Z282,(R (R Z5264 u56 56) u120 120),Z282,Z282⟩,⟨Z1345,Z7362,Z1345,Z1345⟩,Z2241,Z3323⟩,⟨⟨Z539,Z5774,Z539,Z539⟩,⟨(R u93 Z1486 93),Z7652,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u44 (R u16 Z2454 16) 44),Z3677⟩,⟨⟨(R u16 Z787 16),Z6272,(R u16 Z787 16),(R u16 Z787 16)⟩,(R Z1658 u80 80),(R u113 Z2720 113),(R (R Z4738 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4874 u8 8) u72 72),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1170,Z6708,Z1170,Z1170⟩,(R u39 Z2032 39),(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5533,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1374,Z7512,Z1374,Z1374⟩,(R u45 Z2312 45),Z3422⟩,⟨⟨Z561,(R (R Z5859 u56 56) u120 120),Z561,Z561⟩,⟨(R u29 Z1508 29),Z7724,(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2522,Z3733⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6380,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,(R u39 Z1770 39),(R Z2786 u120 120),(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4974,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1198,Z7084,Z1198,Z1198⟩,Z2136,Z3205⟩,⟨⟨Z482,(R (R Z5621 u56 56) u120 120),Z482,Z482⟩,⟨Z1406,Z7533,Z1406,Z1406⟩,(R u45 Z2335 45),Z3528⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6108,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u29 Z1555 29),(R u113 Z2557 113),Z3813⟩,⟨⟨(R u20 Z996 20),Z6456,(R u20 Z996 20),(R u20 Z996 20)⟩,(R u44 Z1835 44),(R u113 Z2934 113),(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5047 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),Z7207,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u44 Z2193 44),Z3274⟩,⟨⟨Z504,Z5715,Z504,Z504⟩,⟨(R u20 Z1430 20),Z7567,(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u45 Z2385 45),Z3596⟩,⟨⟨(R Z721 u80 80),Z6192,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u93 Z1593 93),(R u113 Z2605 113),Z3875⟩,⟨⟨Z1099,Z6536,Z1099,Z1099⟩,(R (R Z1920 u97 97) u103 103),(R u124 Z2987 124),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4852 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1141,Z6628,Z1141,Z1141⟩,Z1973,(R u124 Z3079 124)⟩,⟨⟨(R Z294 u72 72),Z5436,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1351,Z7490,Z1351,Z1351⟩,(R u44 Z2247 44),Z3328⟩,⟨⟨Z544,Z5797,Z544,Z544⟩,⟨(R u93 Z1492 93),Z7679,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R Z2486 u80 80) u108 108),Z3688⟩,⟨⟨(R u16 Z796 16),Z6288,(R u16 Z796 16),(R u16 Z796 16)⟩,(R Z1735 u33 33),Z2751,(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4888 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1175,Z6950,Z1175,Z1175⟩,(R (R (R Z2079 u72 72) u103 103) u120 120),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z406,(R (R Z5568 u56 56) u120 120),Z406,Z406⟩,⟨Z1382,Z7517,Z1382,Z1382⟩,(R u109 Z2316 109),Z3451⟩,⟨⟨Z565,Z6032,Z565,Z565⟩,⟨(R u93 Z1528 93),Z7762,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2527 49),Z3741⟩,⟨⟨Z954,Z6404,Z954,Z954⟩,(R Z1815 u97 97),Z2831,(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4998 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1203,Z7089,Z1203,Z1203⟩,Z2156,Z3211⟩,⟨⟨Z488,(R (R Z5643 u56 56) u120 120),Z488,Z488⟩,⟨Z1410,Z7537,Z1410,Z1410⟩,(R u109 Z2356 109),Z3563⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6128,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u29 Z1565 29),(R u49 Z2576 49),Z3843⟩,⟨⟨(R u20 Z1004 20),Z6480,(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z1850,Z2965,(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5120,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1304 u81 81),Z7226,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u44 Z2199 44),(R u124 Z3296 124)⟩,⟨⟨Z508,Z5733,Z508,Z508⟩,⟨(R u124 Z1446 124),Z7583,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u45 (R u39 Z2396 39) 45),Z3619⟩,⟨⟨Z750,Z6212,Z750,Z750⟩,Z1606,(R u113 Z2615 113),Z3879⟩,⟨⟨Z1111,Z6556,Z1111,Z1111⟩,Z1934,Z2999,(R (R Z4827 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4858 u8 8) u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1145,Z6668,Z1145,Z1145⟩,(R u39 Z1983 39),(R u124 Z3085 124)⟩,⟨⟨Z298,(R (R Z5469 u56 56) u120 120),Z298,Z298⟩,⟨Z1356,Z7496,Z1356,Z1356⟩,(R u44 Z2255 44),Z3339⟩,⟨⟨Z548,(R (R Z5803 u56 56) u120 120),Z548,Z548⟩,⟨(R u93 Z1499 93),Z7696,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3713⟩,⟨⟨Z883,Z6360,Z883,Z883⟩,Z1753,Z2768,(R (R Z4750 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1181,Z6987,Z1181,Z1181⟩,(R u45 Z2084 45),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z446 65),Z5592,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z7522,Z1394,Z1394⟩,(R u109 Z2322 109),Z3465⟩,⟨⟨(R u44 Z575 44),Z6060,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1532 93),Z7817,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2549 113),Z3767⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6420,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,(R u44 Z1820 44),(R (R Z2837 u103 103) u120 120),(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u68 Z176 68),(R (R Z5008 u56 56) u120 120),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z7110,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,Z2182,Z3235⟩,⟨⟨Z496,(R (R Z5659 u56 56) u120 120),Z496,Z496⟩,⟨Z1414,Z7543,Z1414,Z1414⟩,(R u109 Z2360 109),Z3572⟩,⟨⟨(R u16 Z682 16),Z6148,(R u16 Z682 16),(R u16 Z682 16)⟩,(R u29 Z1569 29),(R u49 Z2586 49),Z3854⟩,⟨⟨(R u93 Z1076 93),Z6500,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u68 Z1857 68),(R Z2972 u60 60),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨Z244,(R (R Z5144 u56 56) u120 120),Z244,Z244⟩,⟨Z1323,Z7281,Z1323,Z1323⟩,Z2229,(R u124 Z3303 124)⟩,⟨⟨Z512,(R (R Z5743 u56 56) u120 120),Z512,Z512⟩,⟨(R u124 Z1455 124),Z7607,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u109 Z2411 109),Z3635⟩,⟨⟨(R Z773 u80 80),Z6232,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1628,(R (R Z2649 u56 56) u60 60),Z3883⟩,⟨⟨Z1120,Z6572,Z1120,Z1120⟩,Z1943,(R Z3020 u60 60),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4842 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1131,Z6596,Z1131,Z1131⟩,Z1962,(R u124 Z3030 124)⟩,⟨⟨(R Z269 u8 8),(R (R Z5179 u56 56) u120 120),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1336,Z7318,Z1336,Z1336⟩,(R Z2238 u108 108),Z3318⟩,⟨⟨Z535,(R (R Z5757 u56 56) u120 120),Z535,Z535⟩,⟨(R u29 Z1483 29),Z7628,(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2435,Z3647⟩,⟨⟨(R u16 Z781 16),Z6256,(R u16 Z781 16),(R u16 Z781 16)⟩,(R Z1655 u80 80),(R u113 Z2708 113),(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4869 u8 8) u72 72),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1155,Z6692,Z1155,Z1155⟩,(R u39 Z2001 39),(R u124 Z3096 124)⟩,⟨⟨Z340,Z5525,Z340,Z340⟩,⟨Z1368,Z7506,Z1368,Z1368⟩,(R (R u44 Z2268 44) u60 60),Z3413⟩,⟨⟨Z557,(R (R Z5843 u56 56) u120 120),Z557,Z557⟩,⟨(R u29 Z1505 29),Z7709,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2512 113),Z3729⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6370,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,(R Z1762 u97 97),(R Z2783 u120 120),(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4931,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1195,Z7054,Z1195,Z1195⟩,(R u109 Z2121 109),Z3182⟩,⟨⟨Z475,Z5612,Z475,Z475⟩,⟨Z1402,Z7528,Z1402,Z1402⟩,(R u45 Z2332 45),Z3501⟩,⟨⟨Z594,Z6084,Z594,Z594⟩,Z1552,(R u113 Z2554 113),Z3797⟩,⟨⟨(R u20 Z991 20),Z6444,(R u20 Z991 20),(R u20 Z991 20)⟩,(R u44 Z1829 44),(R u113 Z2927 113),(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u84 84),(R (R Z5038 u56 56) u120 120),(R (R (R u68 Z192 68) u72 72) u84 84),(R (R (R u68 Z192 68) u72 72) u84 84)⟩,⟨(R u29 Z1255 29),Z7146,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2187,Z3264⟩,⟨⟨Z501,(R (R Z5694 u56 56) u120 120),Z501,Z501⟩,⟨(R u20 Z1421 20),Z7558,(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u109 Z2365 109),Z3591⟩,⟨⟨(R Z718 u80 80),Z6180,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u93 Z1590 93),(R u113 Z2602 113),Z3868⟩,⟨⟨(R Z1091 u81 81),Z6524,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u109 Z1905 109),(R u124 Z2984 124),(R (R Z4816 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4848 u8 8) u72 72),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1137,Z6616,Z1137,Z1137⟩,Z1969,(R u124 Z3034 124)⟩,⟨⟨Z290,Z5266,Z290,Z290⟩,⟨Z1347,Z7364,Z1347,Z1347⟩,(R u44 Z2243 44),Z3324⟩,⟨⟨Z541,(R (R Z5775 u56 56) u120 120),Z541,Z541⟩,⟨(R u93 Z1488 93),Z7662,(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2469,Z3680⟩,⟨⟨(R u16 Z789 16),Z6276,(R u16 Z789 16),(R u16 Z789 16)⟩,Z1723,Z2731,(R (R Z4739 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4875 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1171,Z6712,Z1171,Z1171⟩,(R u39 Z2035 39),(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5535,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1377,Z7513,Z1377,Z1377⟩,(R u109 Z2313 109),Z3425⟩,⟨⟨Z562,(R (R Z5864 u56 56) u120 120),Z562,Z562⟩,⟨(R u29 Z1509 29),Z7726,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2523 49),Z3735⟩,⟨⟨(R Z934 u81 81),Z6384,(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1789 u33 33),Z2787,(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4981,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1199,Z7085,Z1199,Z1199⟩,(R u44 Z2150 44),Z3206⟩,⟨⟨Z483,Z5632,Z483,Z483⟩,⟨Z1407,Z7534,Z1407,Z1407⟩,(R u45 Z2336 45),Z3531⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6114,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u29 Z1556 29),(R u113 Z2558 113),Z3816⟩,⟨⟨(R u20 Z998 20),Z6460,(R u20 Z998 20),(R u20 Z998 20)⟩,Z1845,Z2942,(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5053 u56 56) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1292 93),Z7210,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u44 Z2196 44),Z3280⟩,⟨⟨Z505,(R (R Z5721 u56 56) u120 120),Z505,Z505⟩,⟨Z1442,Z7570,Z1442,Z1442⟩,(R u45 (R u39 Z2393 39) 45),Z3613⟩,⟨⟨Z722,Z6196,Z722,Z722⟩,(R u93 Z1594 93),(R u113 Z2612 113),Z3876⟩,⟨⟨Z1102,Z6540,Z1102,Z1102⟩,Z1924,(R u124 Z2988 124),(R (R Z4824 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4853 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1142,Z6656,Z1142,Z1142⟩,Z1974,(R u124 Z3080 124)⟩,⟨⟨(R Z295 u72 72),(R (R Z5439 u56 56) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1353,Z7492,Z1353,Z1353⟩,(R u44 Z2249 44),Z3333⟩,⟨⟨Z545,(R (R Z5798 u56 56) u120 120),Z545,Z545⟩,⟨(R u93 Z1493 93),Z7684,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2487 u80 80) u108 108),Z3691⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z6292,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,(R Z1736 u33 33),Z2754,(R (R Z4746 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4889 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1177,Z6951,Z1177,Z1177⟩,(R (R (R Z2080 u72 72) u103 103) u120 120),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u1 Z408 1),Z5571,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1383,Z7518,Z1383,Z1383⟩,(R u109 Z2318 109),Z3456⟩,⟨⟨(R u44 Z569 44),Z6036,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1529 93),Z7775,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2528 49),Z3756⟩,⟨⟨(R Z962 u17 17),Z6408,(R Z962 u17 17),(R Z962 u17 17)⟩,(R (R Z1817 u97 97) u103 103),(R (R Z2834 u103 103) u120 120),(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5005,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1206 20),Z7091,(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2161,Z3216⟩,⟨⟨Z489,(R (R Z5648 u56 56) u120 120),Z489,Z489⟩,⟨Z1411,Z7538,Z1411,Z1411⟩,(R u109 Z2357 109),Z3564⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6132,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u29 Z1566 29),(R u49 Z2577 49),Z3848⟩,⟨⟨(R u20 Z1007 20),Z6484,(R u20 Z1007 20),(R u20 Z1007 20)⟩,(R u68 Z1851 68),(R Z2967 u60 60),(R (R Z4803 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5122,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,Z7233,Z1307,Z1307⟩,Z2205,(R u124 Z3297 124)⟩,⟨⟨Z509,(R (R Z5734 u56 56) u120 120),Z509,Z509⟩,⟨(R u124 Z1449 124),Z7594,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u45 (R u39 Z2397 39) 45),Z3620⟩,⟨⟨Z767,Z6216,Z767,Z767⟩,(R u16 Z1623 16),(R u113 Z2616 113),Z3880⟩,⟨⟨Z1114,Z6560,Z1114,Z1114⟩,Z1936,Z3012,(R (R Z4829 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4862 u8 8) u72 72),Z35,Z35⟩,⟨Z1146,Z6672,Z1146,Z1146⟩,(R u39 Z1984 39),(R u124 Z3087 124)⟩,⟨⟨(R Z299 u72 72),(R (R Z5477 u56 56) u120 120),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1357,Z7497,Z1357,Z1357⟩,(R u44 Z2257 44),Z3373⟩,⟨⟨Z550,(R (R Z5807 u56 56) u120 120),Z550,Z550⟩,⟨Z1500,Z7700,Z1500,Z1500⟩,(R u113 Z2506 113),Z3719⟩,⟨⟨(R u20 Z894 20),Z6364,(R u20 Z894 20),(R u20 Z894 20)⟩,Z1755,Z2777,(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1184,Z6989,Z1184,Z1184⟩,(R u45 Z2090 45),Z3158⟩,⟨⟨Z455,Z5593,Z455,Z455⟩,⟨Z1395,Z7523,Z1395,Z1395⟩,(R u109 Z2323 109),Z3467⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z6064,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,(R u93 Z1533 93),(R u113 Z2550 113),Z3773⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6428,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,Z1821,(R (R Z2838 u103 103) u120 120),(R (R Z4771 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u68 Z182 68),Z5014,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R (R Z1251 u72 72) u120 120),Z7113,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R Z2183 u108 108),Z3237⟩,⟨⟨Z497,Z5661,Z497,Z497⟩,⟨(R u20 Z1415 20),Z7544,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u109 Z2361 109),Z3574⟩,⟨⟨(R u16 Z683 16),Z6152,(R u16 Z683 16),(R u16 Z683 16)⟩,(R u93 Z1580 93),(R u49 Z2587 49),Z3855⟩,⟨⟨(R u93 Z1077 93),Z6504,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u68 Z1860 68),(R u124 Z2975 124),(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z5151,Z247,Z247⟩,⟨Z1327,Z7284,Z1327,Z1327⟩,Z2232,Z3306⟩,⟨⟨Z522,Z5745,Z522,Z522⟩,⟨(R u124 Z1458 124),Z7618,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u109 Z2412 109),Z3637⟩,⟨⟨(R Z774 u80 80),Z6240,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1647,(R u124 Z2662 124),Z3884⟩,⟨⟨Z1121,Z6580,Z1121,Z1121⟩,Z1948,(R Z3023 u60 60),(R (R Z4836 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4843 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1133,Z6600,Z1133,Z1133⟩,Z1963,(R u124 Z3031 124)⟩,⟨⟨(R Z270 u8 8),(R (R Z5254 u56 56) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1341,Z7335,Z1341,Z1341⟩,(R Z2239 u108 108),Z3319⟩,⟨⟨Z536,Z5768,Z536,Z536⟩,⟨(R u93 Z1484 93),Z7637,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u44 Z2452 44),Z3649⟩,⟨⟨(R u16 Z783 16),Z6260,(R u16 Z783 16),(R u16 Z783 16)⟩,(R Z1656 u80 80),(R u113 Z2714 113),(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4871 u8 8) u72 72),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1158,Z6696,Z1158,Z1158⟩,(R u39 Z2002 39),(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z343,Z5526,Z343,Z343⟩,⟨Z1369,Z7507,Z1369,Z1369⟩,(R u45 Z2298 45),Z3417⟩,⟨⟨Z559,(R (R Z5849 u56 56) u120 120),Z559,Z559⟩,⟨(R u29 Z1506 29),Z7711,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2515 113),Z3730⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6371,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,(R Z1763 u97 97),(R Z2784 u120 120),(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4932,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1196,Z7082,Z1196,Z1196⟩,(R u109 Z2122 109),Z3183⟩,⟨⟨Z478,(R (R Z5613 u56 56) u120 120),Z478,Z478⟩,⟨Z1403,Z7530,Z1403,Z1403⟩,(R u45 Z2333 45),Z3503⟩,⟨⟨(R u68 Z599 68),Z6092,(R u68 Z599 68),(R u68 Z599 68)⟩,Z1553,(R u113 Z2555 113),Z3799⟩,⟨⟨(R u20 Z993 20),Z6448,(R u20 Z993 20),(R u20 Z993 20)⟩,Z1830,(R u113 Z2928 113),(R (R Z4779 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u84 84),Z5042,(R (R (R u68 Z193 68) u72 72) u84 84),(R (R (R u68 Z193 68) u72 72) u84 84)⟩,⟨(R u93 Z1281 93),Z7204,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2188 u108 108),Z3267⟩,⟨⟨Z502,(R (R Z5698 u56 56) u120 120),Z502,Z502⟩,⟨(R u20 Z1424 20),Z7560,(R u20 Z1424 20),(R u20 Z1424 20)⟩,Z2382,Z3594⟩,⟨⟨(R Z719 u80 80),Z6184,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u93 Z1591 93),(R u113 Z2603 113),Z3873⟩,⟨⟨Z1095,Z6528,Z1095,Z1095⟩,(R u109 Z1906 109),(R u124 Z2985 124),(R (R Z4817 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4849 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1138,Z6620,Z1138,Z1138⟩,Z1971,(R u124 Z3035 124)⟩,⟨⟨Z291,(R (R Z5299 u56 56) u120 120),Z291,Z291⟩,⟨Z1348,Z7371,Z1348,Z1348⟩,(R u44 Z2244 44),Z3325⟩,⟨⟨Z542,(R (R Z5779 u56 56) u120 120),Z542,Z542⟩,⟨(R u93 Z1489 93),Z7663,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2483 u80 80) u108 108),Z3682⟩,⟨⟨(R u16 Z790 16),Z6280,(R u16 Z790 16),(R u16 Z790 16)⟩,(R Z1733 u33 33),Z2734,(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1172,Z6887,Z1172,Z1172⟩,(R (R Z2056 u8 8) u56 56),(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5547 u56 56) u120 120),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1380,Z7514,Z1380,Z1380⟩,(R u109 Z2314 109),Z3427⟩,⟨⟨Z563,(R (R Z5865 u56 56) u120 120),Z563,Z563⟩,⟨(R u29 Z1510 29),Z7731,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2524 49),Z3738⟩,⟨⟨(R u20 Z941 20),Z6392,(R u20 Z941 20),(R u20 Z941 20)⟩,(R (R Z1813 u97 97) u103 103),(R u39 Z2807 39),(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4984,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1200,Z7086,Z1200,Z1200⟩,(R u44 Z2151 44),Z3207⟩,⟨⟨Z485,(R (R Z5634 u56 56) u120 120),Z485,Z485⟩,⟨Z1408,Z7535,Z1408,Z1408⟩,(R u45 Z2337 45),Z3536⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6120,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u29 Z1557 29),Z2574,Z3823⟩,⟨⟨(R u20 Z1000 20),Z6464,(R u20 Z1000 20),(R u20 Z1000 20)⟩,Z1847,Z2946,(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5089,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1293 93),Z7211,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u44 Z2197 44),(R u124 Z3291 124)⟩,⟨⟨Z506,Z5724,Z506,Z506⟩,⟨(R u124 Z1443 124),Z7572,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u45 Z2394 45),Z3614⟩,⟨⟨Z724,Z6200,Z724,Z724⟩,(R u93 Z1595 93),(R u113 Z2613 113),Z3877⟩,⟨⟨Z1107,Z6548,Z1107,Z1107⟩,Z1930,Z2989,(R (R Z4825 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1143,Z6660,Z1143,Z1143⟩,Z1975,(R u124 Z3082 124)⟩,⟨⟨(R Z296 u72 72),(R (R Z5460 u56 56) u120 120),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1354,Z7493,Z1354,Z1354⟩,(R u44 Z2251 44),Z3335⟩,⟨⟨Z546,Z5800,Z546,Z546⟩,⟨(R u93 Z1495 93),Z7692,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2492 49),Z3708⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z6352,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,Z1749,(R Z2755 u56 56),(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1178,Z6954,Z1178,Z1178⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u65 Z434 65),(R (R Z5583 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1386,Z7519,Z1386,Z1386⟩,(R u109 Z2319 109),Z3458⟩,⟨⟨(R u16 Z571 16),Z6052,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1530 93),Z7811,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2530 49),Z3763⟩,⟨⟨Z979,Z6412,Z979,Z979⟩,Z1818,(R Z2835 u120 120),(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5006,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1212 20),Z7092,(R u20 Z1212 20),(R u20 Z1212 20)⟩,Z2170,Z3232⟩,⟨⟨Z491,(R (R Z5649 u56 56) u120 120),Z491,Z491⟩,⟨Z1412,Z7540,Z1412,Z1412⟩,(R u109 Z2358 109),Z3566⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6136,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u29 Z1567 29),(R u49 Z2578 49),Z3850⟩,⟨⟨(R u29 Z1044 29),Z6488,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u68 Z1854 68),(R Z2969 u60 60),(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5123 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1321,Z7243,Z1321,Z1321⟩,Z2209,Z3300⟩,⟨⟨Z510,Z5738,Z510,Z510⟩,⟨Z1451,Z7602,Z1451,Z1451⟩,(R u45 Z2398 45),Z3632⟩,⟨⟨(R Z771 u80 80),Z6220,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u16 Z1625 16),(R u113 Z2617 113),Z3881⟩,⟨⟨Z1118,Z6564,Z1118,Z1118⟩,Z1937,Z3017,(R (R Z4831 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4863 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1147,Z6676,Z1147,Z1147⟩,(R u39 Z1987 39),(R u124 Z3089 124)⟩,⟨⟨Z300,(R (R Z5490 u56 56) u120 120),Z300,Z300⟩,⟨Z1358,Z7501,Z1358,Z1358⟩,(R (R u44 Z2263 44) u60 60),Z3375⟩,⟨⟨Z551,(R (R Z5813 u56 56) u120 120),Z551,Z551⟩,⟨(R u29 Z1501 29),Z7702,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2507 113),Z3725⟩,⟨⟨(R u20 Z897 20),Z6366,(R u20 Z897 20),(R u20 Z897 20)⟩,Z1756,Z2778,(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4903 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1187,Z6991,Z1187,Z1187⟩,(R u109 Z2110 109),Z3169⟩,⟨⟨Z459,(R (R Z5594 u56 56) u120 120),Z459,Z459⟩,⟨Z1396,Z7525,Z1396,Z1396⟩,(R u109 Z2325 109),Z3470⟩,⟨⟨(R u44 Z581 44),Z6068,(R u44 Z581 44),(R u44 Z581 44)⟩,(R u93 Z1534 93),(R u113 Z2551 113),Z3793⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6432,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,(R u44 Z1823 44),Z2893,(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u84 84),Z5015,(R (R (R u68 Z188 68) u72 72) u84 84),(R (R (R u68 Z188 68) u72 72) u84 84)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z7114,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,(R Z2184 u108 108),Z3260⟩,⟨⟨Z498,(R (R Z5668 u56 56) u120 120),Z498,Z498⟩,⟨Z1416,Z7545,Z1416,Z1416⟩,(R u109 Z2362 109),Z3575⟩,⟨⟨(R u16 Z684 16),Z6156,(R u16 Z684 16),(R u16 Z684 16)⟩,(R u93 Z1581 93),(R u49 Z2589 49),Z3856⟩,⟨⟨(R u93 Z1082 93),Z6512,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u68 Z1863 68),(R u124 Z2976 124),(R (R Z4813 u8 8) u72 72)⟩⟩,⟨⟨⟨Z256,(R (R Z5153 u56 56) u120 120),Z256,Z256⟩,⟨Z1329,Z7311,Z1329,Z1329⟩,Z2235,(R u124 Z3309 124)⟩,⟨⟨Z531,(R (R Z5748 u56 56) u120 120),Z531,Z531⟩,⟨(R u29 Z1470 29),Z7619,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2420 109),Z3639⟩,⟨⟨Z776,Z6244,Z776,Z776⟩,Z1650,(R u124 Z2668 124),Z3885⟩,⟨⟨Z1124,Z6584,Z1124,Z1124⟩,Z1951,(R u124 Z3026 124),(R (R Z4837 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1134,Z6608,Z1134,Z1134⟩,Z1966,(R u124 Z3032 124)⟩,⟨⟨Z281,Z5257,Z281,Z281⟩,⟨Z1343,Z7338,Z1343,Z1343⟩,(R Z2240 u108 108),Z3320⟩,⟨⟨Z537,(R (R Z5770 u56 56) u120 120),Z537,Z537⟩,⟨(R u93 Z1485 93),Z7638,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u44 (R u16 Z2453 16) 44),Z3675⟩,⟨⟨(R u16 Z784 16),Z6264,(R u16 Z784 16),(R u16 Z784 16)⟩,(R Z1657 u80 80),(R u113 Z2719 113),(R (R Z4737 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1167,Z6704,Z1167,Z1167⟩,Z2030,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R Z347 u72 72),(R (R Z5528 u56 56) u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1370,Z7508,Z1370,Z1370⟩,(R u45 Z2301 45),Z3420⟩,⟨⟨Z560,(R (R Z5853 u56 56) u120 120),Z560,Z560⟩,⟨(R u29 Z1507 29),Z7718,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3732⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6372,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z1765,Z2785,(R (R Z4758 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4933 u56 56) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1197,Z7083,Z1197,Z1197⟩,(R Z2133 u97 97),Z3201⟩,⟨⟨Z481,Z5618,Z481,Z481⟩,⟨Z1404,Z7531,Z1404,Z1404⟩,(R u45 Z2334 45),Z3505⟩,⟨⟨(R u68 Z605 68),Z6100,(R u68 Z605 68),(R u68 Z605 68)⟩,(R u29 Z1554 29),(R u113 Z2556 113),Z3811⟩,⟨⟨(R u20 Z994 20),Z6452,(R u20 Z994 20),(R u20 Z994 20)⟩,(R u44 Z1832 44),(R u113 Z2933 113),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨Z194,(R (R Z5043 u56 56) u120 120),Z194,Z194⟩,⟨(R u93 Z1286 93),Z7206,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2189,Z3268⟩,⟨⟨Z503,(R (R Z5713 u56 56) u120 120),Z503,Z503⟩,⟨Z1425,Z7562,Z1425,Z1425⟩,(R u45 (R u39 Z2384 39) 45),Z3595⟩,⟨⟨(R Z720 u80 80),Z6188,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u93 Z1592 93),(R u113 Z2604 113),Z3874⟩,⟨⟨Z1098,Z6532,Z1098,Z1098⟩,(R u109 Z1917 109),(R u124 Z2986 124),(R (R Z4819 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4850 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1140,Z6624,Z1140,Z1140⟩,Z1972,Z3051⟩,⟨⟨Z293,Z5434,Z293,Z293⟩,⟨Z1349,Z7489,Z1349,Z1349⟩,(R u44 Z2246 44),Z3326⟩,⟨⟨Z543,(R (R Z5785 u56 56) u120 120),Z543,Z543⟩,⟨(R u93 Z1490 93),Z7678,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2484 u80 80) u108 108),Z3684⟩,⟨⟨(R u16 Z793 16),Z6284,(R u16 Z793 16),(R u16 Z793 16)⟩,(R Z1734 u33 33),Z2742,(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4887 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1173,Z6948,Z1173,Z1173⟩,Z2067,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5555 u56 56) u120 120),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1381,Z7516,Z1381,Z1381⟩,(R u109 Z2315 109),Z3430⟩,⟨⟨Z564,(R (R Z5871 u56 56) u120 120),Z564,Z564⟩,⟨(R u93 Z1527 93),Z7760,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2525 49),Z3739⟩,⟨⟨Z953,Z6400,Z953,Z953⟩,(R (R Z1814 u97 97) u103 103),Z2828,(R (R Z4763 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4987 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,Z7087,Z1201,Z1201⟩,(R u44 Z2152 44),Z3208⟩,⟨⟨Z486,(R (R Z5639 u56 56) u120 120),Z486,Z486⟩,⟨Z1409,Z7536,Z1409,Z1409⟩,(R u45 Z2339 45),Z3540⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6124,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u29 Z1564 29),Z2575,Z3830⟩,⟨⟨(R u20 Z1002 20),Z6472,(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R u68 Z1848 68),Z2952,(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5111 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1299 93),Z7214,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u44 Z2198 44),Z3293⟩,⟨⟨Z507,Z5732,Z507,Z507⟩,⟨Z1445,Z7582,Z1445,Z1445⟩,(R u45 Z2395 45),Z3615⟩,⟨⟨(R u16 Z729 16),Z6204,(R u16 Z729 16),(R u16 Z729 16)⟩,Z1604,(R u113 Z2614 113),Z3878⟩,⟨⟨Z1108,Z6552,Z1108,Z1108⟩,Z1931,Z2997,(R (R Z4826 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4857 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1144,Z6664,Z1144,Z1144⟩,Z1976,(R u124 Z3083 124)⟩,⟨⟨(R Z297 u72 72),Z5464,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1355,Z7495,Z1355,Z1355⟩,(R u44 Z2253 44),Z3337⟩,⟨⟨Z547,Z5802,Z547,Z547⟩,⟨(R u93 Z1497 93),Z7694,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2496 49),Z3710⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z6356,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,Z1752,(R Z2757 u56 56),(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120),Z88,Z88⟩,⟨Z1180,Z6955,Z1180,Z1180⟩,(R (R Z2082 u72 72) u120 120),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z440 65),Z5588,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,Z7521,Z1392,Z1392⟩,(R u109 Z2320 109),Z3460⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z6056,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u93 Z1531 93),Z7816,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2532 49),Z3765⟩,⟨⟨Z980,Z6416,Z980,Z980⟩,Z1819,(R (R Z2836 u103 103) u120 120),(R (R Z4769 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5007,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1229,Z7093,Z1229,Z1229⟩,Z2179,Z3234⟩,⟨⟨Z492,Z5657,Z492,Z492⟩,⟨Z1413,Z7542,Z1413,Z1413⟩,(R u109 Z2359 109),Z3569⟩,⟨⟨Z671,Z6140,Z671,Z671⟩,(R u29 Z1568 29),(R u49 Z2579 49),Z3852⟩,⟨⟨(R u93 Z1070 93),Z6496,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1856,(R Z2970 u60 60),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5134 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1322,Z7271,Z1322,Z1322⟩,Z2215,(R u124 Z3302 124)⟩,⟨⟨Z511,(R (R Z5739 u56 56) u120 120),Z511,Z511⟩,⟨(R u124 Z1452 124),Z7604,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u109 Z2409 109),Z3633⟩,⟨⟨(R Z772 u80 80),Z6224,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u16 Z1626 16),Z2628,Z3882⟩,⟨⟨Z1119,Z6568,Z1119,Z1119⟩,Z1940,Z3018,(R (R Z4833 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z4864 u8 8) u56 56) u72 72) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,Z6680,Z1148,Z1148⟩,(R u39 Z1996 39),(R u124 Z3091 124)⟩,⟨⟨(R u39 Z320 39),(R (R Z5499 u56 56) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1359,Z7503,Z1359,Z1359⟩,(R (R u44 Z2266 44) u60 60),Z3382⟩,⟨⟨Z555,(R (R Z5839 u56 56) u120 120),Z555,Z555⟩,⟨(R u29 Z1502 29),Z7704,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2508 113),Z3726⟩,⟨⟨Z926,Z6368,Z926,Z926⟩,(R Z1760 u97 97),(R Z2781 u120 120),(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4910,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1190,Z7011,Z1190,Z1190⟩,(R u109 Z2115 109),Z3180⟩,⟨⟨Z471,(R (R Z5604 u56 56) u120 120),Z471,Z471⟩,⟨Z1400,Z7526,Z1400,Z1400⟩,(R u109 Z2328 109),Z3471⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z6072,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,(R u93 Z1535 93),(R u113 Z2552 113),Z3794⟩,⟨⟨(R Z988 u81 81),Z6436,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1824,(R u49 Z2895 49),(R (R Z4774 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u84 84),(R (R Z5017 u56 56) u120 120),(R (R (R u68 Z190 68) u72 72) u84 84),(R (R (R u68 Z190 68) u72 72) u84 84)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z7137,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,(R Z2185 u108 108),Z3261⟩,⟨⟨Z499,(R (R Z5676 u56 56) u120 120),Z499,Z499⟩,⟨(R u20 Z1418 20),Z7552,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u109 Z2363 109),Z3578⟩,⟨⟨Z696,Z6164,Z696,Z696⟩,(R u93 Z1582 93),(R u49 Z2590 49),Z3861⟩,⟨⟨(R u93 Z1083 93),Z6516,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R Z1865 u108 108),Z2978,(R (R Z4814 u8 8) u72 72)⟩⟩,⟨⟨⟨Z265,Z5158,Z265,Z265⟩,⟨Z1330,Z7312,Z1330,Z1330⟩,(R Z2236 u108 108),(R Z3314 u120 120)⟩,⟨⟨Z533,(R (R Z5749 u56 56) u120 120),Z533,Z533⟩,⟨(R u29 Z1474 29),Z7624,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2421 109),Z3642⟩,⟨⟨(R u16 Z778 16),Z6248,(R u16 Z778 16),(R u16 Z778 16)⟩,(R Z1653 u80 80),(R (R Z2677 u84 84) u120 120),Z3886⟩,⟨⟨Z1125,Z6588,Z1125,Z1125⟩,Z1954,(R u124 Z3028 124),(R (R Z4838 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19818 ok19818)
