import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s26099 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 864791194214252568) (lf 1351717) (lf 1351717)) (node (lf 126458200121538) (lf 1130531060959739942) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638257833) (lf 9003056051943247773766) (lf 15638257833) (lf 15638257833))) (node (node (lf 92918464454789) (lf 92369916755996) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926672416781) (lf 8265105201110486532124) (lf 59926672416781) (lf 59926672416781)) (node (lf 12322920488879004368910) (lf 6789041405042750504968) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 9224480056519836713138)) (node (node (lf 44533509398543) (lf 139650862661699) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702591025301) (lf 963875885051199534) (lf 134702591025301) (lf 134702591025301)) (node (lf 712789) (lf 8707610877302113878028) (lf 712789) (lf 712789)) (lf 70927023792239)) (node (node (lf 12282175639) (lf 864791193677381648) (lf 12282175639) (lf 12282175639)) (node (lf 1564843) (lf 1130480481410842632) (lf 1564843) (lf 1564843)) (node (lf 141302345474257) (lf 891802890870849572) (lf 141302345474257) (lf 141302345474257)) (lf 3260711))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 9371900836136794882072) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094341) (lf 1130517868833275972) (lf 7047094341) (lf 7047094341)) (lf 13429788191944845590604)) (node (node (lf 1155085) (lf 107214062026798) (lf 1155085) (lf 1155085)) (node (lf 61026184060967) (lf 1008905283852566580) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 9445471630853560107016) (lf 14430150867) (lf 14430150867)) (lf 69826975031351)) (node (node (lf 936828446616682632) (lf 1135024762163740739) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407757334) (lf 1135012671294242868) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056413) (lf 8707754992490189996044) (lf 2056413) (lf 2056413)) (lf 2105599)) (node (node (lf 31337759301641) (lf 9298113855443775946768) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058221) (lf 1153059502443986952) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 9002947946860493013028) (lf 1876131) (lf 1876131)) (lf 3408183))) (node (node (node (lf 11074117765) (lf 819734301515366416) (lf 11074117765) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 6641602571436743295004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59929625468997) (lf 1130531063778312272) (lf 59929625468997) (lf 59929625468997)) (lf 9298226494919463764140)) (node (node (lf 95117487743109) (lf 783720897659125804) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369121227842879504) (lf 9297942734051098345516) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 134704470319301) (lf 8707745983091911983112) (lf 134704470319301) (lf 134704470319301)) (lf 17249001657)) (node (node (lf 46732801187861) (lf 8264825971336519286800) (lf 46732801187861) (lf 46732801187861)) (node (lf 171527639564312) (lf 8265105215404137693238) (lf 171527639564312) (lf 171527639564312)) (node (lf 8389369933) (lf 1152999578522746894) (lf 8389369933) (lf 8389369933)) (lf 3162371)) (node (node (lf 84122707067016) (lf 9371648634557661675544) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564855) (lf 1130512367651176462) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 1044942872669356080) (lf 6778560549) (lf 6778560549)) (lf 3391821))) (node (node (node (lf 10134560903) (lf 878296495538143256) (lf 10134560903) (lf 10134560903)) (node (lf 8560118005452542083208) (lf 7896026204447548293148) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130305886822541) (lf 1153055653616377972) (lf 130305886822541) (lf 130305886822541)) (lf 15906709713)) (node (node (lf 3154255887) (lf 1144013269854871604) (lf 3154255887) (lf 3154255887)) (node (lf 1482805) (lf 7896161321232462676012) (lf 1482805) (lf 1482805)) (node (lf 7986667543) (lf 9445804897225986129928) (lf 7986667543) (lf 7986667543)) (lf 2056435)) (node (node (lf 117108525670533) (lf 105564391735312) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526441) (lf 1144037463540351072) (lf 12953526441) (lf 12953526441)) (node (lf 794719) (lf 9445624759837960749076) (lf 794719) (lf 794719)) (lf 3375389)) (node (node (lf 12751913102) (lf 7895981166252251250712) (lf 12751913102) (lf 12751913102)) (node (lf 1614019) (lf 1130494776941264932) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 8560181070686570725444) (lf 7449927719) (lf 7449927719)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 918839887301017624) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575395639430) (lf 138001863180336) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 9445831952908610863174) (lf 7449976939) (lf 7449976939))) (node (node (lf 684626317392527492) (lf 105564056289308) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130303739125925) (lf 783720904437121068) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436448785) (lf 5534689829625983565832) (lf 5436448785) (lf 5436448785)) (lf 16980549875)) (node (node (lf 5435957261) (lf 1135019264605519939) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759972) (lf 8265060175009817395246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 712729) (lf 891789696731316236) (lf 712729) (lf 712729)) (lf 115457101795695841518534718)) (node (node (lf 118209782161559) (lf 918839886764146704) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056363) (lf 1130493675550572552) (lf 2056363) (lf 2056363)) (node (lf 1153045214564942032) (lf 7305793448880598712356) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506477))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 9371954879332323426328) (lf 56628540203047) (lf 56628540203047)) (node (lf 860241) (lf 1130537660042870852) (lf 860241) (lf 860241)) (lf 15906726061)) (node (node (lf 42334217707533) (lf 12886278307) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 112163072311372) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 891787497708060680) (lf 14430134419) (lf 14430134419)) (lf 16577880247)) (node (node (lf 1204243) (lf 1135030259721961539) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 7896161325630509187124) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728715) (lf 8707908114877520871436) (lf 1728715) (lf 1728715)) (lf 17249067201)) (node (node (lf 3825410069) (lf 9298167898639304491024) (lf 3825410069) (lf 3825410069)) (node (lf 16980091053) (lf 1130511268005314572) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 7305793449980110340134) (lf 1990891) (lf 1990891)) (lf 3211577))) (node (node (node (lf 13221798021) (lf 918813493921603600) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 7895981168451274506268) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827885064449117683724) (lf 1130538760359821392) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16040943791)) (node (node (lf 112711552868493) (lf 107215270019116) (lf 112711552868493) (lf 112711552868493)) (node (lf 167129056116752) (lf 864791195556429868) (lf 167129056116752) (lf 167129056116752)) (node (lf 134705007206549) (lf 9445615746041636225032) (lf 134705007206549) (lf 134705007206549)) (lf 16443580601)) (node (node (lf 99516071190675) (lf 6641530507245635469328) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288719513) (lf 963882483328925772) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305037) (lf 9445615749340171108366) (lf 15101305037) (lf 15101305037)) (lf 3482023)) (node (node (lf 101165338624136) (lf 819747501359153176) (lf 101165338624136) (lf 101165338624136)) (node (lf 2089151) (lf 1153059502846640142) (lf 2089151) (lf 2089151)) (node (lf 15638241445) (lf 1153030364848504880) (lf 15638241445) (lf 15638241445)) (lf 3359055))) (node (node (node (lf 11208351879) (lf 105564056256536) (lf 11208351879) (lf 11208351879)) (node (lf 3154485291) (lf 954868684588482588) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 5460866824533992112136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 130857723298000)) (node (node (lf 11745239183) (lf 1008906378532118582) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864357) (lf 9298122878036193493036) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211661586583) (lf 7231763265011608305676) (lf 118211661586583) (lf 118211661586583)) (lf 114852675792889672658419804)) (node (node (lf 7822122132367603810436) (lf 864785696119160848) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 499763) (lf 9298113888429124780108) (lf 499763) (lf 499763)) (node (lf 1040479) (lf 9445831925420820168724) (lf 1040479) (lf 1040479)) (lf 3490077)) (node (node (lf 122058542596238) (lf 864786796167675928) (lf 122058542596238) (lf 122058542596238)) (node (lf 1613893) (lf 1130512369127571492) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 8707800059272789360708) (lf 15638257863) (lf 15638257863)) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 1135012669415194648) (lf 125906229469349) (lf 125906229469349)) (node (lf 4765294601) (lf 138004547862576) (lf 4765294601) (lf 4765294601)) (node (lf 16040943819) (lf 9445831973799331790956) (lf 16040943819) (lf 16040943819))) (node (node (lf 756688309946753156) (lf 954848888547205148) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1062952877763674276) (lf 819750800967778350) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436448785) (lf 8559955857719852957704) (lf 5436448785) (lf 5436448785)) (lf 16980549845)) (node (node (lf 5436219409) (lf 1008922877850550356) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424645268) (lf 9371909855430677545006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 794649) (lf 8560117989505461846028) (lf 794649) (lf 794649)) (lf 9445881521099197104318)) (node (node (lf 14429642887) (lf 1135012668878323728) (lf 14429642887) (lf 14429642887)) (node (lf 8389107765) (lf 1130511267736879112) (lf 8389107765) (lf 8389107765)) (node (lf 942181) (lf 7674737337554715590692) (lf 942181) (lf 942181)) (lf 3457327))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 819747501627588636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 1130517868967493702) (lf 1663051) (lf 1663051)) (lf 15906676941)) (node (node (lf 81000834017446539126980612) (lf 116561320149076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 138551351378044) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433491) (lf 7305739390291907379208) (lf 7852433491) (lf 7852433491)) (lf 16577781975)) (node (node (lf 14161191059) (lf 5756068777307456864272) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 963875885588070454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 9445408583757311688718) (lf 1810525) (lf 1810525)) (lf 17249050817)) (node (node (lf 204809) (lf 6420169582758764707864) (lf 204809) (lf 204809)) (node (lf 4228309039) (lf 1130531059214909452) (lf 4228309039) (lf 4228309039)) (node (lf 7315726437) (lf 8560181054193896308774) (lf 7315726437) (lf 7315726437)) (lf 3440955))) (node (node (node (lf 2617319431) (lf 963877532305375248) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402121) (lf 864786796436111388) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082885) (lf 1130537662458789992) (lf 114912724082885) (lf 114912724082885)) (lf 1144045712696983726)) (node (node (lf 112711552966797) (lf 1008913530458210348) (lf 112711552966797) (lf 112711552966797)) (node (lf 7717969971) (lf 918839888643194924) (lf 7717969971) (lf 7717969971)) (node (lf 1098999269653364884) (lf 8781541966586139164680) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140753999134904)) (node (node (lf 117110136283283) (lf 7895909104260166680592) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639129) (lf 963886881375436884) (lf 12416639129) (lf 12416639129)) (node (lf 16980353237) (lf 675621311187435540) (lf 16980353237) (lf 16980353237)) (lf 3178765)) (node (node (lf 85837127663780156267462668) (lf 1134999475275661336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441922748) (lf 1130512368053829652) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547845) (lf 7674728341350577111096) (lf 16443547845) (lf 16443547845)) (lf 3539279))) (node (node (node (lf 13356032135) (lf 954846689523949592) (lf 13356032135) (lf 13356032135)) (node (lf 11745452171) (lf 1144019868938387484) (lf 11745452171) (lf 11745452171)) (node (lf 5436399631) (lf 7231754255613330292744) (lf 5436399631) (lf 5436399631)) (lf 1990771)) (node (node (lf 1187857) (lf 116561320345684) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 8264952088618760306734) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 8559955859918876213260) (lf 135804116066455) (lf 135804116066455)) (lf 141304224719085)) (node (node (lf 7822230220957885309060) (lf 864786795630805008) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 417835) (lf 9298167931624653324364) (lf 417835) (lf 417835)) (node (lf 17114587351) (lf 9445615753738217619478) (lf 17114587351) (lf 17114587351)) (lf 3195173)) (node (node (lf 6509764625) (lf 9297942723055982067736) (lf 6509764625) (lf 6509764625)) (node (lf 117111747289221) (lf 1130534359360454692) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 9445795923012080205892) (lf 16040911015) (lf 16040911015)) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 9298077831044803428376) (lf 125906229436549) (lf 125906229436549)) (node (lf 860231) (lf 1130531062167699512) (lf 860231) (lf 860231)) (lf 68726792478797)) (node (node (lf 13624254603) (lf 1144000075715338268) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763625100) (lf 819754099502661684) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123159329734800) (lf 9445408580458776805384) (lf 123159329734800) (lf 123159329734800)) (lf 16443416757)) (node (node (lf 114908697059465) (lf 1144030866671910996) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633159703) (lf 918839889180065844) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608356753915930) (lf 8560172032700990390284) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 211114890608736)) (node (node (lf 31337759301653) (lf 8265060158517142978576) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559221) (lf 1130533257969762312) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 9002902910864219226148) (lf 1892581) (lf 1892581)) (lf 3244337))) (node (node (node (lf 10000343173) (lf 878285499884830736) (lf 10000343173) (lf 10000343173)) (node (lf 127005875314855) (lf 963862689703706652) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053954476615417994) (lf 1130537660177088582) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 15906480301)) (node (node (lf 95118293049483) (lf 123158389915744) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 1135030262674980960) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5704818709) (lf 9445561702846107680776) (lf 5704818709) (lf 5704818709)) (lf 17249001717)) (node (node (lf 1220629) (lf 864774701002719248) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 7896125297933001785398) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 8560027918612425900046) (lf 6510321693) (lf 6510321693)) (lf 2105569)) (node (node (lf 101715094462613) (lf 7822122132363240767512) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575599) (lf 1152998479011733516) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 936849882931986480) (lf 7315693637) (lf 7315693637)) (lf 3350935))) (node (node (node (lf 2617434119) (lf 1134986279256612880) (lf 2617434119) (lf 2617434119)) (node (lf 128105521160329) (lf 864790094971043868) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323589) (lf 1153059509154873452) (lf 130306155323589) (lf 130306155323589)) (lf 17248936169)) (node (node (lf 7527046286980976582794) (lf 1008901980485607470) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388627) (lf 1135012670757371948) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 8560226073697495678984) (lf 1761367) (lf 1761367)) (lf 1024123)) (node (node (lf 99516071190661) (lf 774711504548495376) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973658265) (lf 1008923977160851542) (lf 101716973658265) (lf 101716973658265)) (node (lf 16980353181) (lf 8560172037099036901396) (lf 16980353181) (lf 16980353181)) (lf 3178773)) (node (node (lf 120958896808084) (lf 6715389545532692463640) (lf 120958896808084) (lf 120958896808084)) (node (lf 565315) (lf 1153059503249293332) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 9445624779629170049080) (lf 7449944167) (lf 7449944167)) (lf 3424599))) (node (node (node (lf 84122371432583) (lf 1008913529116033048) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416811) (lf 9371864809538799108124) (lf 59926672416811) (lf 59926672416811)) (node (lf 12322920488879407054918) (lf 8707493781512778776584) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 16577896691)) (node (node (lf 44531361898509) (lf 123158187999299) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573461) (lf 9297978763947629002798) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108003719927611542) (lf 8560027917512914272268) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9445872513900345000124)) (node (node (lf 10268893331) (lf 864790094165737488) (lf 10268893331) (lf 10268893331)) (node (lf 1548467) (lf 9298167936022699835476) (lf 1548467) (lf 1548467)) (node (lf 794719) (lf 9445669796933746163734) (lf 794719) (lf 794719)) (lf 3326245)) (node (node (lf 1351843) (lf 7527082313574408159256) (lf 1351843) (lf 1351843)) (node (lf 1026937276495052932) (lf 137999849750566) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 9002947965552190685254) (lf 1908841) (lf 1908841)) (lf 3195245))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 10773348927599370608674) (lf 7527091320773662916632) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 117661100425350) (lf 1130534359494672422) (lf 117661100425350) (lf 117661100425350)) (node (lf 1908965) (lf 9445777909713082318918) (lf 1908965) (lf 1908965))) (node (node (lf 92919001325701) (lf 783712101566103580) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403915789) (lf 9298122869240100470812) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 7231763262812585050120) (lf 1712209) (lf 1712209)) (lf 2007157)) (node (node (lf 1140957193) (lf 139651064529022) (lf 1140957193) (lf 1140957193)) (node (lf 103915996881045) (lf 1008911881324986414) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167513) (lf 9445480640251838119948) (lf 5839167513) (lf 5839167513)) (lf 70927023726655)) (node (node (lf 14429659287) (lf 7527091316375616405520) (lf 14429659287) (lf 14429659287)) (node (lf 2056383) (lf 1130481580922486792) (lf 2056383) (lf 2056383)) (node (lf 1153045214564942032) (lf 936838887815643172) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3309863))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 8265105198911463276568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 860229) (lf 1130531062973005892) (lf 860229) (lf 860229)) (lf 13429720636300764741676)) (node (node (lf 24740957888523) (lf 98967322124340) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026184060943) (lf 105565331456054) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309199059) (lf 6789149491433807593480) (lf 16309199059) (lf 16309199059)) (lf 13798700558169410289718)) (node (node (lf 114358941237388) (lf 1135024766928781398) (lf 114358941237388) (lf 114358941237388)) (node (lf 93696104730988573316399126) (lf 1144019870549000244) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827027) (lf 9076689873965052117004) (lf 1827027) (lf 1827027)) (lf 17249067233)) (node (node (lf 1677910025) (lf 9371900831738748370960) (lf 1677910025) (lf 1677910025)) (node (lf 12685058205) (lf 1130493675819008012) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 9076734923155465437220) (lf 1925351) (lf 1925351)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 105564056190992) (lf 13221601413) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 6715389547731715719196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551661581) (lf 1130533262801600592) (lf 59928551661581) (lf 59928551661581)) (lf 1957999)) (node (node (lf 112709673787525) (lf 810742501865848876) (lf 112709673787525) (lf 112709673787525)) (node (lf 167129056133164) (lf 864790096044785708) (lf 167129056133164) (lf 167129056133164)) (node (lf 117112149942421) (lf 8781532959386884407304) (lf 117112149942421) (lf 117112149942421)) (lf 16577798329)) (node (node (lf 83418980732527781374738436) (lf 9297843639466133225488) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115288719541) (lf 9371954895824997842998) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241755165) (lf 7674674275065304383502) (lf 6241755165) (lf 6241755165)) (lf 3260675)) (node (node (lf 101165338640532) (lf 774711505085366296) (lf 101165338640532) (lf 101165338640532)) (node (lf 17114325175) (lf 1130517865209397262) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 1153029265336860720) (lf 15906709733) (lf 15906709733)) (lf 3457357))) (node (node (node (lf 11208302727) (lf 783709902542848024) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962468488) (lf 9297978754052024352796) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8707854109071898132676) (lf 1153059509691744372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17248919761)) (node (node (lf 9731956875) (lf 105565331415094) (lf 9731956875) (lf 9731956875)) (node (lf 29140480991253) (lf 8265096202707324796972) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426780905495) (lf 9445831918823750402056) (lf 65426780905495) (lf 65426780905495)) (lf 2056427)) (node (node (lf 117110136348821) (lf 963862688898400272) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526425) (lf 1144052856703139964) (lf 12953526425) (lf 12953526425)) (node (lf 8523620447) (lf 9445669795834234535956) (lf 8523620447) (lf 8523620447)) (lf 3391773)) (node (node (lf 14899396750) (lf 9297933715856727310360) (lf 14899396750) (lf 14899396750)) (node (lf 1630403) (lf 137999715532836) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 8781541999571487998020) (lf 7986798631) (lf 7986798631)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 95119098552453) (lf 954868684320047128) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436399685) (lf 138001997414448) (lf 5436399685) (lf 5436399685)) (node (lf 16040960235) (lf 9445795929609149972560) (lf 16040960235) (lf 16040960235))) (node (node (lf 756683911430455428) (lf 105563585798172) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130303739125901) (lf 810742502201393196) (lf 130303739125901) (lf 130303739125901)) (node (lf 794705) (lf 666607514862911496) (lf 794705) (lf 794705)) (lf 16443662549)) (node (node (lf 44533509398541) (lf 963886874261880899) (lf 44533509398541) (lf 44533509398541)) (node (lf 9002857885867424759956) (lf 7896161322331974303790) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794709) (lf 936825693676109836) (lf 794709) (lf 794709)) (lf 9445881521099734106334)) (node (node (lf 12282159251) (lf 954868683783176208) (lf 12282159251) (lf 12282159251)) (node (lf 1126004373065187498) (lf 1130494775062216712) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 140752589668560) (lf 7674728330355460833316) (lf 140752589668560) (lf 140752589668560)) (lf 3522861))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 9372080980121890029592) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 663561) (lf 1130538759554515012) (lf 663561) (lf 663561)) (lf 139104127639725)) (node (node (lf 24740957888517) (lf 13087801512) (lf 24740957888517) (lf 24740957888517)) (node (lf 91277957943850287122137102) (lf 116561118822484) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929188018558074372242) (lf 1044909887320358920) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17114783975)) (node (node (lf 1543675923) (lf 1135030264486920288) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 9298122882434240004148) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 9003056020057410568204) (lf 2056403) (lf 2056403)) (lf 141304358772929)) (node (node (lf 204821) (lf 9372080975723843518480) (lf 204821) (lf 204821)) (node (lf 16980091037) (lf 1130512367516958732) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 7674728331454972461094) (lf 1990819) (lf 1990819)) (lf 3277113))) (node (node (node (lf 7231862348606289805445) (lf 918841536031588368) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 8264916049926136627228) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947084) (lf 1153059507275825232) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114718439)) (node (node (lf 95118293049477) (lf 954857684640227372) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 7896026213243641315372) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 7674737322161552801800) (lf 134704470204565) (lf 134704470204565)) (lf 17248886969)) (node (node (lf 117108257235091) (lf 864776900026007568) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526455) (lf 1008918479602712652) (lf 12953526455) (lf 12953526455)) (node (lf 16980386013) (lf 8560181040999756775438) (lf 16980386013) (lf 16980386013)) (lf 3514795)) (node (node (lf 237595) (lf 105564391800856) (lf 237595) (lf 237595)) (node (lf 106115624304824) (lf 1130493676355878932) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 1153035862406725680) (lf 16443613413) (lf 16443613413)) (lf 3408207))) (node (node (node (lf 13355835527) (lf 105563317362712) (lf 13355835527) (lf 13355835527)) (node (lf 11745468587) (lf 963875883843239964) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 6124949611188743929864) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140753462198480)) (node (node (lf 11745222795) (lf 112163071557699) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864341) (lf 9371909854331165917228) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164759) (lf 7305550241306580729868) (lf 135804116164759) (lf 135804116164759)) (lf 114852675792889672658288700)) (node (node (lf 7822230220957885309074) (lf 7527046280379342618640) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 499739) (lf 9371900864724097204300) (lf 499739) (lf 499739)) (node (lf 15101321431) (lf 7305649325995941199894) (lf 15101321431) (lf 15101321431)) (lf 3522845)) (node (node (lf 1946361873) (lf 7527055291976643887128) (lf 1946361873) (lf 1946361873)) (node (lf 5704884293) (lf 1130517866685792292) (lf 5704884293) (lf 5704884293)) (node (lf 15638257831) (lf 8781587035567761784900) (lf 15638257831) (lf 15638257831)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 1144019868669952024) (lf 99517413499013) (lf 99517413499013)) (node (lf 663623) (lf 140754333728816) (lf 663623) (lf 663623)) (lf 16040943787)) (node (node (lf 1006739467) (lf 963856087936163868) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 105564794585134) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206733) (lf 8781316786604770230280) (lf 15101206733) (lf 15101206733)) (lf 16980549813)) (node (node (lf 82209907429028706310520840) (lf 1135023662652096579) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1499191) (lf 9298167915131978907694) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 9445561705045130936332) (lf 761931) (lf 761931)) (lf 9408965512754617893054)) (node (node (lf 14429905047) (lf 1144019868133081104) (lf 14429905047) (lf 14429905047)) (node (lf 4094009373) (lf 1130512367248523272) (lf 4094009373) (lf 4094009373)) (node (lf 827459) (lf 8560181053094384680996) (lf 827459) (lf 827459)) (lf 3522863))) (node (node (node (lf 2483200005) (lf 3211649) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 105564391833628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 630859) (lf 1130531063107223622) (lf 630859) (lf 630859)) (lf 15906676909)) (node (node (lf 86321394720907) (lf 117660831776854) (lf 86321394720907) (lf 86321394720907)) (node (lf 855780147877691534) (lf 139650863005822) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5704933397) (lf 7674674271766769500168) (lf 5704933397) (lf 5704933397)) (lf 16577781943)) (node (node (lf 12013723795) (lf 756688309945827344) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1008911881861857334) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321749) (lf 6789140487533087719438) (lf 6510321749) (lf 6510321749)) (lf 17249050849)) (node (node (lf 466969) (lf 6641530511643681980440) (lf 466969) (lf 466969)) (node (lf 8523341879) (lf 1130533258238197772) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 9445624769733565399078) (lf 7852597349) (lf 7852597349)) (lf 3473723))) (node (node (node (lf 1543626759) (lf 1008895936393117712) (lf 1543626759) (lf 1543626759)) (node (lf 101716168319113) (lf 7527055294175667142684) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724082829) (lf 1130538761970434152) (lf 114912724082829) (lf 114912724082829)) (lf 16040960233)) (node (node (lf 6346382602072256233604) (lf 1144008871808360492) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282405043) (lf 954868685662224428) (lf 12282405043) (lf 12282405043)) (node (lf 1098995421161226388) (lf 9002902895471056437256) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 135256306679992)) (node (node (lf 86321931657349) (lf 8264843985735028801552) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115288703145) (lf 1008922877649223764) (lf 106115288703145) (lf 106115288703145)) (node (lf 14832803997) (lf 7674584206371291693076) (lf 14832803997) (lf 14832803997)) (lf 3195149)) (node (node (lf 103914386137229) (lf 1144006674530418712) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441922744) (lf 1130531059751780372) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547813) (lf 9445615772429915291704) (lf 16443547813) (lf 16443547813)) (lf 3293523))) (node (node (node (lf 1122313) (lf 963853888912908312) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 7822338307344378200092) (lf 15772016811) (lf 15772016811)) (node (lf 7449747471) (lf 7305541231908302716936) (lf 7449747471) (lf 7449747471)) (lf 7986913395)) (node (node (lf 9346855575561) (lf 117660629778499) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025196665124454420) (lf 864791195690647598) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108007568553951430) (lf 8781316788803793485836) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139104664395965)) (node (node (lf 1237015) (lf 7527055287578597376016) (lf 1237015) (lf 1237015)) (node (lf 417819) (lf 9371954907919625748556) (lf 417819) (lf 417819)) (node (lf 1827031) (lf 7674737329858134196246) (lf 1827031) (lf 1827031)) (lf 3227941)) (node (node (lf 158336117047312) (lf 9371729699350954491928) (lf 158336117047312) (lf 158336117047312)) (node (lf 1026937276964839618) (lf 1130537657895387172) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577781959) (lf 9445804930211334963268) (lf 16577781959) (lf 16577781959)) (lf 3178857)))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 9371864807339775852568) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581641) (lf 1130537659237564472) (lf 581641) (lf 581641)) (lf 68726792478765)) (node (node (lf 11476787339) (lf 94569275613228) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 105565197238324) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 7231862342004387381256) (lf 1728595) (lf 1728595)) (lf 139104664330421)) (node (node (lf 114908697043081) (lf 1008923975214694486) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407855654) (lf 954868686199095348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827037) (lf 8781532961585907662860) (lf 1827037) (lf 1827037)) (lf 17249067261)) (node (node (lf 1677910037) (lf 9298077826646756917264) (lf 1677910037) (lf 1677910037)) (node (lf 12953559213) (lf 1130534357481406472) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 9076689887159191650340) (lf 1925349) (lf 1925349)) (lf 3375413))) (node (node (node (lf 11074084997) (lf 702640711203520528) (lf 11074084997) (lf 11074084997)) (node (lf 100617059360903) (lf 1008898685977493532) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679437) (lf 1130538759688732742) (lf 1679437) (lf 1679437)) (lf 139104127590605)) (node (node (lf 112710479093899) (lf 138549740724348) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071961176664227982) (lf 1144037461929738336) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433429) (lf 7305793433487435923464) (lf 7852433429) (lf 7852433429)) (lf 16577896681)) (node (node (lf 29139004497941) (lf 7526956208386795044880) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 8265060179407863906358) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820749) (lf 8781388847497343172622) (lf 6241820749) (lf 6241820749)) (lf 2105537)) (node (node (lf 101715094462601) (lf 7895909108658213191704) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581247) (lf 1153059502712422412) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 1153022668266995760) (lf 7315693605) (lf 7315693605)) (lf 3547567))) (node (node (node (lf 4764917767) (lf 1143993478645571600) (lf 4764917767) (lf 4764917767)) (node (lf 828755251310133384) (lf 7896017197248293535772) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912724033677) (lf 1130537662861443182) (lf 114912724033677) (lf 114912724033677)) (lf 16040927441)) (node (node (lf 7527046286980775231620) (lf 105565196410932) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308953267) (lf 1144019870012129324) (lf 16308953267) (lf 16308953267)) (node (lf 5839151175) (lf 9445669789237164769288) (lf 5839151175) (lf 5839151175)) (lf 1040507)) (node (node (lf 117108257235077) (lf 783718703803252752) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416622761) (lf 1135024766727454806) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976408625308) (lf 9445615752638705991700) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3277077)) (node (node (lf 120958896808076) (lf 864785696656031768) (lf 120958896808076) (lf 120958896808076)) (node (lf 581699) (lf 1130531059885998102) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 9445669815625443835960) (lf 7986815079) (lf 7986815079)) (lf 3473751))) (node (node (node (lf 92918464454791) (lf 1134990677303123992) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964941) (lf 7896161312436369653788) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322848423588385046542) (lf 9076428662987640897544) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16443662515)) (node (node (lf 26939175854089) (lf 123158390112352) (lf 26939175854089) (lf 26939175854089)) (node (lf 103916265447573) (lf 9371765740242601426990) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553853078) (lf 7231871351402665394188) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9445872513899808129212)) (node (node (lf 100615582834835) (lf 7527082309176361648144) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548459) (lf 9371954912317672259668) (lf 1548459) (lf 1548459)) (node (lf 794705) (lf 9445804904922567524374) (lf 794705) (lf 794705)) (lf 3162407)) (node (node (lf 1368227) (lf 7896017195049270280216) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 1130511269750145062) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 197919140266084) (lf 9076734941847163109446) (lf 197919140266084) (lf 197919140266084)) (lf 3244397))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 10773348923200854310916) (lf 7896026202248525037592) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 126457193447558) (lf 1130538757541249062) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638241449) (lf 9445795924111591833670) (lf 15638241449) (lf 15638241449))) (node (node (lf 92919001391241) (lf 810737553593761820) (lf 92919001391241) (lf 92919001391241)) (node (lf 90673421238059478307651596) (lf 9371909845535072895004) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 663629) (lf 7305550239107557474312) (lf 663629) (lf 663629)) (lf 68727329169461)) (node (node (lf 26939175837705) (lf 963882476215304259) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322458773) (lf 1135012670891589678) (lf 134702322458773) (lf 134702322458773)) (node (lf 794711) (lf 828739301008605196) (lf 794711) (lf 794711)) (lf 115457138711704186634616894)) (node (node (lf 100615582834823) (lf 7822239221555506102288) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466539) (lf 1130484879457419272) (lf 1466539) (lf 1466539)) (node (lf 123709958095056) (lf 7305739405685070168100) (lf 123709958095056) (lf 123709958095056)) (lf 3326247))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 9298122867041077215256) (lf 1368103) (lf 1368103)) (node (lf 565257) (lf 1130533261996294212) (lf 565257) (lf 565257)) (lf 16980484331)) (node (node (lf 24740957921293) (lf 100066833752118) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049777679) (lf 963870387090407478) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 9445480638052814864392) (lf 14295916691) (lf 14295916691)) (lf 17114783987)) (node (node (lf 114358941237384) (lf 1144031961552699459) (lf 114358941237384) (lf 114358941237384)) (node (lf 101717107957911) (lf 7822338320538517733428) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827019) (lf 9445624755439914237964) (lf 1827019) (lf 1827019)) (lf 17249067201)) (node (node (lf 3825410071) (lf 8265105194513416765456) (lf 3825410071) (lf 3825410071)) (node (lf 16980091061) (lf 1130494775330652172) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 9445669804630327558180) (lf 1990887) (lf 1990887)) (lf 3506487))) (node (node (node (lf 11074183301) (lf 105562780491792) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 864785696924467228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947140) (lf 1130534362313244752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8523735087)) (node (node (lf 95118293082253) (lf 810742495423397932) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369121227842879504) (lf 8264952087519248678956) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 134705007206597) (lf 9002893888271801679880) (lf 134705007206597) (lf 134705007206597)) (lf 17248985321)) (node (node (lf 83418980840614172431630340) (lf 9371630615761105649680) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107974297) (lf 9372080996614564446262) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389369885) (lf 9445561706144642564110) (lf 8389369885) (lf 8389369885)) (lf 3293443)) (node (node (lf 828746454143238280) (lf 783718704340123672) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564847) (lf 1130531059349127182) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 1044943972181000240) (lf 16443580645) (lf 16443580645)) (lf 3490125))) (node (node (node (lf 13355786375) (lf 878297595049787416) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962452104) (lf 9371765730346996776988) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8117504253868195217548) (lf 1153059509825962102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17248886993)) (node (node (lf 96216999387275) (lf 105565330628662) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987412501) (lf 9371900847131911159852) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038389123694614) (lf 6051171644292049518604) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2072701)) (node (node (lf 117110136283269) (lf 1008898685172187152) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416524441) (lf 7896161338824648720460) (lf 12416524441) (lf 12416524441)) (node (lf 778327) (lf 8781695095570539806740) (lf 778327) (lf 778327)) (lf 3440925)) (node (node (lf 14899724438) (lf 9371720692151699734552) (lf 14899724438) (lf 14899724438)) (node (lf 1663171) (lf 1130504672546062372) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 9445624786226239815748) (lf 6912794663) (lf 6912794663)) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3277175) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 963875883574804504) (lf 125905692598437) (lf 125905692598437)) (node (lf 581701) (lf 138002668585008) (lf 581701) (lf 581701)) (node (lf 15906726091) (lf 9445804936808404729936) (lf 15906726091) (lf 15906726091))) (node (node (lf 756688309476966532) (lf 107215269888028) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130303739076749) (lf 105564660367404) (lf 130303739076749) (lf 130303739076749)) (node (lf 663569) (lf 6789068426640514777096) (lf 663569) (lf 663569)) (lf 16443662517)) (node (node (lf 3288473609) (lf 963886881576763476) (lf 3288473609) (lf 3288473609)) (node (lf 9002839869819446395028) (lf 8265096203806836424750) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510256153) (lf 1044912086343614476) (lf 6510256153) (lf 6510256153)) (lf 9445881521099734106302)) (node (node (lf 14429642899) (lf 963875883037933584) (lf 14429642899) (lf 14429642899)) (node (lf 4094074925) (lf 137997836484616) (lf 4094074925) (lf 4094074925)) (node (lf 140752589652176) (lf 8560172045895129923620) (lf 140752589652176) (lf 140752589652176)) (lf 3359023))) (node (node (node (lf 1409392645) (lf 3473791) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109418018) (lf 783718704608559132) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7047094281) (lf 1153029265336860699) (lf 7047094281) (lf 7047094281)) (lf 130307900154029)) (node (node (lf 42334217805837) (lf 112161461657676) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218744414351) (lf 117660630450262) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 1152996279987863560) (lf 1744981) (lf 1744981)) (lf 17114783959)) (node (node (lf 10134659219) (lf 1144037459110920259) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 918839889314283574) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056395) (lf 9445777877827245113356) (lf 2056395) (lf 2056395)) (lf 2105597)) (node (node (lf 1677893641) (lf 756690509505986584) (lf 1677893641) (lf 1677893641)) (node (lf 9298023808193998979228) (lf 936825696562053132) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8929278100447367282850) (lf 9445615762534310641702) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359035))) (node (node (node (lf 1105927) (lf 954870333050617872) (lf 1105927) (lf 1105927)) (node (lf 101716168335497) (lf 9371720694350722990108) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939107644646129676) (lf 1130533264412213352) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16040911023)) (node (node (lf 112710479093893) (lf 963864884029186092) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 8264961094718503436332) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 8560181037701221892104) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140753999134952)) (node (node (lf 99516339626131) (lf 7526974222785304559632) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107875993) (lf 1135019269169315916) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101304989) (lf 9445624756539425865742) (lf 15101304989) (lf 15101304989)) (lf 3547567)) (node (node (lf 1286173) (lf 963862689435271192) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151800) (lf 1130504671472320532) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 1153049056546455600) (lf 15906676933) (lf 15906676933)) (lf 3440975))) (node (node (node (lf 11208417415) (lf 107215269855256) (lf 11208417415) (lf 11208417415)) (node (lf 11611234443) (lf 1008911880117026844) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898083468) (lf 630578717843881992) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140753462165712)) (node (node (lf 11745222791) (lf 112163273834572) (lf 11745222791) (lf 11745222791)) (node (lf 64324987297813) (lf 9371954890327439704108) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 8559928838321111941132) (lf 135804653068487) (lf 135804653068487)) (lf 114852675792889672121417788)) (node (node (lf 7822230218758660702340) (lf 7822194185559232315408) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1007677) (lf 8265105227498765598796) (lf 1007677) (lf 1007677)) (node (lf 17114603743) (lf 7674584207470803320854) (lf 17114603743) (lf 17114603743)) (lf 3178785)) (node (node (lf 6509797401) (lf 7822203197156533583896) (lf 6509797401) (lf 6509797401)) (node (lf 97926681115943859833552900) (lf 1130531060825522212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 9445669822222513602628) (lf 16577847527) (lf 16577847527)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 7822338305145354944536) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047094343) (lf 1130511270958104632) (lf 7047094343) (lf 7047094343)) (lf 9224444023324234301610)) (node (node (lf 9597722763) (lf 1008892084880957468) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763674252) (lf 918829992770109486) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14027432081) (lf 9445399573259522048008) (lf 14027432081) (lf 14027432081)) (lf 16443547861)) (node (node (lf 79724190736521) (lf 1135023667417153620) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772698647) (lf 9372080992216517935150) (lf 31339772698647) (lf 31339772698647)) (node (lf 778267) (lf 7305793435686459179020) (lf 778267) (lf 778267)) (lf 2105473)) (node (node (lf 7896026202252887867526) (lf 7822338300747308433424) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107757) (lf 1130517864806744072) (lf 8389107757) (lf 8389107757)) (node (lf 876647) (lf 8707755005684329529380) (lf 876647) (lf 876647)) (lf 3178801))) (node (node (node (lf 4630814725) (lf 107212852977692) (lf 4630814725) (lf 4630814725)) (node (lf 100617059377319) (lf 918826693429919772) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772262603) (lf 1130533262130511942) (lf 15772262603) (lf 15772262603)) (lf 16980484301)) (node (node (lf 95117487743115) (lf 123156577935456) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 1008918477992099916) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 8560117987306438590472) (lf 64327135158293) (lf 64327135158293)) (lf 16577650871)) (node (node (lf 14161207443) (lf 6346364587667236257808) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1135012671428460598) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321741) (lf 7305649321597894688782) (lf 6510321741) (lf 6510321741)) (lf 17249050817)) (node (node (lf 3825410057) (lf 864776900562878488) (lf 3825410057) (lf 3825410057)) (node (lf 8523341871) (lf 1130534357749841932) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 9445669805729839185958) (lf 7047258149) (lf 7047258149)) (lf 3506491))) (node (node (node (lf 2617368583) (lf 1008885487811190800) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160357) (lf 7822203199355556839452) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871749) (lf 1153059508886437992) (lf 130305886871749) (lf 130305886871749)) (lf 17248936173)) (node (node (lf 7526974222789667537028) (lf 105564793757742) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170899) (lf 963875884916981804) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 9076689871766028861448) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140753999036600)) (node (node (lf 99516339658901) (lf 9297861653864642740240) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115288703129) (lf 1135023667215827028) (lf 106115288703129) (lf 106115288703129)) (node (lf 16980353229) (lf 828743699055116308) (lf 16980353229) (lf 16980353229)) (lf 3293453)) (node (node (lf 103364630315148) (lf 6420241640352802766872) (lf 103364630315148) (lf 103364630315148)) (node (lf 140750441906360) (lf 1130537656821645332) (lf 140750441906360) (lf 140750441906360)) (node (lf 15369543845) (lf 7674737348549831868472) (lf 15369543845) (lf 15369543845)) (lf 3424597))) (node (node (node (lf 1677860873) (lf 963877532842246168) (lf 1677860873) (lf 1677860873)) (node (lf 8633859947400709554314) (lf 7896125283639350624284) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449698375) (lf 7674476113383164837896) (lf 7449698375) (lf 7449698375)) (lf 7852679251)) (node (node (lf 1140973581) (lf 117660831973462) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025331) (lf 7896026214343152943150) (lf 134702591025331) (lf 134702591025331)) (node (lf 999917328870719638) (lf 9445399575458545303564) (lf 999917328870719638) (lf 999917328870719638)) (lf 9445872513900345131228)) (node (node (lf 47832447000599) (lf 7822203192758487072784) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178124558540946620442) (lf 9298122900026426048596) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2089183) (lf 8560181045397803286550) (lf 2089183) (lf 2089183)) (lf 3260709)) (node (node (lf 303139) (lf 6715425574329711493144) (lf 303139) (lf 303139)) (node (lf 954875284410613892) (lf 1130538757407031332) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577781927) (lf 9445831951809099235396) (lf 16577781927) (lf 16577781927)) (lf 3211625)))) (node (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855906) (lf 7896161310237346398232) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7047012361) (lf 1153059505665212472) (lf 7047012361) (lf 7047012361)) (lf 68726792429645)) (node (node (lf 13624270987) (lf 107213927809068) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994343) (lf 918833291304992820) (lf 34637904994343) (lf 34637904994343)) (node (lf 5839167571) (lf 7305649318299359805448) (lf 5839167571) (lf 5839167571)) (lf 9298262528114529304756)) (node (node (lf 79724123619464) (lf 1008923970718318659) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 963875885453852724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 9076680866765797359628) (lf 1810643) (lf 1810643)) (lf 17249067261)) (node (node (lf 3825410071) (lf 9371864802941729341456) (lf 3825410071) (lf 3825410071)) (node (lf 12953559197) (lf 1130537656016338952) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 9445624768634053771300) (lf 1990885) (lf 1990885)) (lf 3424565))) (node (node (node (lf 13221568645) (lf 774698305241579536) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 1134999475544096796) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 1153030364848939078) (lf 44535388872717) (lf 44535388872717)) (lf 139104127590573)) (node (node (lf 112711552835723) (lf 138551552704636) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 864786797509853228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 7674728314962298044424) (lf 64327135043605) (lf 64327135043605)) (lf 16577896633)) (node (node (lf 46731190542357) (lf 7822104113566684741648) (lf 46731190542357) (lf 46731190542357)) (node (lf 1405154423445291032) (lf 9298077847537477845046) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 8389369941) (lf 9445480641351349747726) (lf 8389369941) (lf 8389369941)) (lf 17248821441)) (node (node (lf 101715094446217) (lf 8264843990133075312664) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114341567) (lf 1130494775464869902) (lf 17114341567) (lf 17114341567)) (node (lf 7852564549) (lf 891820483057057840) (lf 7852564549) (lf 7852564549)) (lf 3293509))) (node (node (node (lf 4765048839) (lf 702645109250031640) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468516) (lf 864791194482688028) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 121510062301325) (lf 1153059509289091182) (lf 121510062301325) (lf 121510062301325)) (lf 17248936145)) (node (node (lf 7527046286980976582788) (lf 963869282075697204) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16308920467) (lf 7822338316140471222316) (lf 16308920467) (lf 16308920467)) (node (lf 7986667591) (lf 9445777875628221857800) (lf 7986667591) (lf 7986667591)) (lf 2072827)) (node (node (lf 117110136316053) (lf 810740301567524880) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 1144031965982212182) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 7674737328758622568468) (lf 1826911) (lf 1826911)) (lf 3162391)) (node (node (lf 990895282651824268) (lf 7527046284777389129752) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 614467) (lf 1130533258909286422) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 9445804923614265196600) (lf 7047274567) (lf 7047274567)) (lf 3490135))) (node (node (node (lf 92919001325703) (lf 1135014318682636312) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055082509) (lf 9298113862040845713436) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920488879407054862) (lf 9445363544462503018504) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16577880275)) (node (node (lf 3288473615) (lf 138551351017539) (lf 3288473615) (lf 3288473615)) (node (lf 101716973625493) (lf 918839888777412654) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 7305658327697637818380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9335178535360133824700)) (node (node (lf 118207768879251) (lf 7822230214356251344912) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056381) (lf 9372081013107238862932) (lf 2056381) (lf 2056381)) (node (lf 1056865) (lf 7305658340891777351716) (lf 1056865) (lf 1056865)) (lf 3211559)) (node (node (lf 1400995) (lf 9297969744653746339864) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 1130512369261789222) (lf 1630279) (lf 1630279)) (node (lf 1908967) (lf 9445669823322025230406) (lf 1908967) (lf 1908967)) (lf 3260781))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195253) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 9297978751853001097240) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035945575395639430) (lf 1153059504457252902) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908905) (lf 9445804931310846591046) (lf 1908905) (lf 1908905))) (node (node (lf 6198790635083801870468) (lf 105563585536028) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 90673421238057828838834188) (lf 9372080982320913285148) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6510223437) (lf 9445372551661757775880) (lf 6510223437) (lf 6510223437)) (lf 13724904574675183108148)) (node (node (lf 3288473613) (lf 1008918473160097859) (lf 3288473613) (lf 3288473613)) (node (lf 6936804533563976614036) (lf 1144019870146347054) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510272537) (lf 882782497342357516) (lf 6510272537) (lf 6510272537)) (lf 115457138711704186097745982)) (node (node (lf 118207768879239) (lf 9371765723749927010320) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056371) (lf 1130485978969063432) (lf 2056371) (lf 2056371)) (node (lf 140752589668572) (lf 7674674287159932289060) (lf 140752589668572) (lf 140752589668572)) (lf 3457325))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 30239724199943) (lf 9298167903037351002136) (lf 30239724199943) (lf 30239724199943)) (node (lf 7046995977) (lf 1130534361507938372) (lf 7046995977) (lf 7046995977)) (lf 15906726093)) (node (node (lf 42333143965709) (lf 100066832965686) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122169894) (lf 1008906383364194358) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16309215443) (lf 882780298319101960) (lf 16309215443) (lf 16309215443)) (lf 16577880279)) (node (node (lf 114358941221000) (lf 1144031966183538774) (lf 114358941221000) (lf 114358941221000)) (node (lf 101717107859607) (lf 8265060178308352278580) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056415) (lf 9445669791436188024844) (lf 2056415) (lf 2056415)) (lf 17249067233)) (node (node (lf 1677893641) (lf 9298122862643030704144) (lf 1677893641) (lf 1677893641)) (node (lf 12684992669) (lf 137998104920076) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 9445561719338782097446) (lf 1892547) (lf 1892547)) (lf 3178809))) (node (node (node (lf 13221666949) (lf 107215269789712) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335525) (lf 7822194192156302082076) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344237589254090412032012) (lf 1130537660848177232) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17114718443)) (node (node (lf 112710479126669) (lf 105564659540012) (lf 112710479126669) (lf 112710479126669)) (node (lf 167129056133136) (lf 9297969755648862617644) (lf 167129056133136) (lf 167129056133136)) (node (lf 121510330671253) (lf 9076680864566774104072) (lf 121510330671253) (lf 121510330671253)) (lf 17248985273)) (node (node (lf 86321931657363) (lf 756690508969115664) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416639157) (lf 954875284074168396) (lf 12416639157) (lf 12416639157)) (node (lf 15101305045) (lf 7305793436785970806798) (lf 15101305045) (lf 15101305045)) (lf 3350935)) (node (node (lf 101165338640520) (lf 810740302104395800) (lf 101165338640520) (lf 101165338640520)) (node (lf 17114325167) (lf 1130534357884059662) (lf 17114325167) (lf 17114325167)) (node (lf 15638241477) (lf 1062958370958917680) (lf 15638241477) (lf 15638241477)) (lf 3539277))) (node (node (node (lf 10134610055) (lf 819738699561877528) (lf 10134610055) (lf 10134610055)) (node (lf 1400875) (lf 918839887569453084) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 5239505895649074839560) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 140753462198504)) (node (node (lf 9731956871) (lf 107215270101046) (lf 9731956871) (lf 9731956871)) (node (lf 31339638464533) (lf 8265105209906579554348) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164807) (lf 6789041407241773760524) (lf 135804116164807) (lf 135804116164807)) (lf 70926889558125)) (node (node (lf 6641530511650192507012) (lf 1144006673993547792) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7084382990303170461848) (lf 8265096220299510841420) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 8523604055) (lf 9445804903823055896596) (lf 8523604055) (lf 8523604055)) (lf 3473693)) (node (node (lf 14899724430) (lf 6641611576436974796824) (lf 14899724430) (lf 14899724430)) (node (lf 1728707) (lf 1130511269615927332) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 8560226106682844512324) (lf 16577798375) (lf 16577798375)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3342711) (lf 1335429) (lf 1335429)) (node (lf 99517145063557) (lf 1008911879848591384) (lf 99517145063557) (lf 99517145063557)) (node (lf 7047012421) (lf 138004279394352) (lf 7047012421) (lf 7047012421)) (node (lf 15906726059) (lf 9445831958406169002064) (lf 15906726059) (lf 15906726059))) (node (node (lf 756688309946753158) (lf 918820090991370268) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 846771849111306380) (lf 1008900885806055468) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223377) (lf 7305577260705321746440) (lf 6510223377) (lf 6510223377)) (lf 16980549861)) (node (node (lf 44533509398537) (lf 1008922871206674499) (lf 44533509398537) (lf 44533509398537)) (node (lf 9002857884217955877012) (lf 9298122879135705120814) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 696345) (lf 1152998479011119116) (lf 696345) (lf 696345)) (lf 9445881521099733975230)) (node (node (lf 12282159239) (lf 1008911879311720464) (lf 12282159239) (lf 12282159239)) (node (lf 4094074909) (lf 1130504670667014152) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 9445615761434799013924) (lf 843877) (lf 843877)) (lf 3408175))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 810740302372831260) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 860169) (lf 1153059506470518852) (lf 860169) (lf 860169)) (lf 16980484325)) (node (node (lf 80999653353768227677749252) (lf 116559508168788) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384971407) (lf 123158188589152) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704933445) (lf 7231952413996934955016) (lf 5704933445) (lf 5704933445)) (lf 17114783927)) (node (node (lf 12013707411) (lf 1144037463741677664) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 954868686333313078) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967398977738) (lf 666610813397794830) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 17249050849)) (node (node (lf 3825410069) (lf 6346382606463792283672) (lf 3825410069) (lf 3825410069)) (node (lf 1564735) (lf 1130517865075179532) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 7674737338654227218470) (lf 1876069) (lf 1876069)) (lf 3391803))) (node (node (node (lf 1543577607) (lf 963849490866397200) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160359) (lf 6715398554930970476572) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939109294114897932) (lf 1130534363923857512) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 17114718383)) (node (node (lf 112711552835717) (lf 1008900880973979692) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691405331) (lf 9297978762848117375020) (lf 3691405331) (lf 3691405331)) (node (lf 990909030104334484) (lf 8707754990291166740488) (lf 990909030104334484) (lf 990909030104334484)) (lf 1153056760913526968)) (node (node (lf 117108525670547) (lf 7822122127965194256400) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639145) (lf 1144026468424073292) (lf 12416639145) (lf 12416639145)) (node (lf 14832804045) (lf 9445669792535699652622) (lf 14832804045) (lf 14832804045)) (lf 3178761)) (node (node (lf 1946329101) (lf 1008898685709058072) (lf 1946329101) (lf 1946329101)) (node (lf 1153027620231151800) (lf 1130511268542185492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 7305793459875714990136) (lf 15906676901) (lf 15906676901)) (lf 3457359))) (node (node (node (lf 13355901063) (lf 918817891968114712) (lf 13355901063) (lf 13355901063)) (node (lf 15772000427) (lf 1135012669683630108) (lf 15772000427) (lf 15772000427)) (node (lf 7449747527) (lf 6789032397843495747592) (lf 7449747527) (lf 7449747527)) (lf 140753327947984)) (node (node (lf 783705509597364358) (lf 116561118134339) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93089501971846011145191444) (lf 864790096179003438) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122609976533143) (lf 666609713886167052) (lf 122609976533143) (lf 122609976533143)) (lf 114852565098911132447113276)) (node (node (lf 7822230220957683957892) (lf 7895981161854204739600) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516147) (lf 9371909871923351961676) (lf 516147) (lf 516147)) (node (lf 1843423) (lf 9445561710542689075222) (lf 1843423) (lf 1843423)) (lf 3178789)) (node (node (lf 6509797393) (lf 7895990173451506008088) (lf 6509797393) (lf 6509797393)) (node (lf 125908377247941) (lf 1130533259848810532) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 9445777908613570691140) (lf 16040911047) (lf 16040911047)) (lf 3195235)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 7896125281440327368728) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436399625) (lf 1130512370469748792) (lf 5436399625) (lf 5436399625)) (lf 1941613)) (node (node (lf 11476770955) (lf 1134992876326379548) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 1008901985317683246) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206673) (lf 675614714117668872) (lf 15101206673) (lf 15101206673)) (lf 16443547829)) (node (node (lf 114908697059469) (lf 1144030862041055299) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424767508519) (lf 864791196093300788) (lf 65424767508519) (lf 65424767508519)) (node (lf 614427) (lf 7674728317161321299980) (lf 614427) (lf 614427)) (lf 70927023841377)) (node (node (lf 1253401) (lf 7896125277042280857616) (lf 1253401) (lf 1253401)) (node (lf 8389107741) (lf 1130531058946473992) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 8781541981979301953572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211569))) (node (node (node (lf 9463472261) (lf 684626312694005776) (lf 9463472261) (lf 9463472261)) (node (lf 127005338443943) (lf 954855490448949276) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980235) (lf 1130534361642156102) (lf 13758980235) (lf 13758980235)) (lf 16980484269)) (node (node (lf 112709673787531) (lf 123156577386563) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071952929991475342) (lf 1008923975550238806) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7852433477) (lf 8781478916191355863048) (lf 7852433477) (lf 7852433477)) (lf 9372058511608756486326)) (node (node (lf 945853788350218387) (lf 6641512492847125954576) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653868811560468630) (lf 1144019870683217974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389402717) (lf 7674584203072756809742) (lf 8389402717) (lf 8389402717)) (lf 141304224555201)) (node (node (lf 84122774184073) (lf 7526974227183351070744) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575607) (lf 1130538755796418572) (lf 12953575607) (lf 12953575607)) (node (lf 7852630117) (lf 9445804913718660546598) (lf 7852630117) (lf 7852630117)) (lf 3522875))) (node (node (node (lf 4764852231) (lf 1008913528579162128) (lf 4764852231) (lf 4764852231)) (node (lf 128104447385737) (lf 7895990175650529263644) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871693) (lf 1130537662727225452) (lf 130305886871693) (lf 130305886871693)) (lf 16040960209)) (node (node (lf 7527046280383705464964) (lf 963865983540813870) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16308936883) (lf 1008911881190768684) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653250196) (lf 9445624753240890982408) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 140753864818872)) (node (node (lf 117108525703317) (lf 9371648630159615164432) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526453) (lf 1144030866470584404) (lf 12953526453) (lf 12953526453)) (node (lf 14832738461) (lf 7305793440084505690132) (lf 14832738461) (lf 14832738461)) (lf 3522833)) (node (node (lf 120956816359564) (lf 6641602569237720039448) (lf 120956816359564) (lf 120956816359564)) (node (lf 1597507) (lf 1153002877058244628) (lf 1597507) (lf 1597507)) (node (lf 9003074085041038983332) (lf 8560181064089500958776) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408215))) (node (node (node (lf 9739988966106397196292) (lf 1008889885857701912) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 8265060165114212745244) (lf 1417261) (lf 1417261)) (node (lf 7449665551) (lf 8559919828922833928200) (lf 7449665551) (lf 7449665551)) (lf 7852679219)) (node (node (lf 26939175854093) (lf 123158188548192) (lf 26939175854093) (lf 26939175854093)) (node (lf 99517816152213) (lf 8264961095818015064110) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951382) (lf 7305649320498383061004) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445872513900345131196)) (node (node (lf 84023517546404981246148614) (lf 9297942718657935556624) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564861) (lf 9371909876321398472788) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 9445624760937472376854) (lf 1843297) (lf 1843297)) (lf 3309861)) (node (node (lf 319523) (lf 864790094702608408) (lf 319523) (lf 319523)) (node (lf 1026932878448541828) (lf 1153059504323035172) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 8560226107782356140102) (lf 15503777959) (lf 15503777959)) (lf 3342697)))) (node (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 8412490009117514285188) (lf 9298113859841822457880) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 663621) (lf 1130512371275055172) (lf 663621) (lf 663621)) (lf 68726792233005)) (node (node (lf 909820592747806859) (lf 95668786454574) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 26941189316623) (lf 954862088324022324) (lf 26941189316623) (lf 26941189316623)) (node (lf 102158438002440724053245970) (lf 7674584199774221926408) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2023543)) (node (node (lf 936828446616682632) (lf 1008923977362178134) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104703966975552176150) (lf 1008911881727639604) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810635) (lf 8560181039900245147660) (lf 1810635) (lf 1810635)) (lf 141304359002305)) (node (node (lf 204823) (lf 7896161305839299887120) (lf 204823) (lf 204823)) (node (lf 16980123837) (lf 1130538755527983112) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 8560226089090658467876) (lf 1876163) (lf 1876163)) (lf 3359031))) (node (node (node (lf 10000375941) (lf 783705504496336912) (lf 10000375941) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 1144006674798854172) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928820162573) (lf 1153059506604736582) (lf 59928820162573) (lf 59928820162573)) (lf 139104127393965)) (node (node (lf 86321394720901) (lf 139651064332414) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189365777) (lf 8264925065921484406828) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974726246480931749908) (lf 8560172030501967134728) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17249001705)) (node (node (lf 46732801155093) (lf 7895891089861657165840) (lf 46732801155093) (lf 46732801155093)) (node (lf 171527639580696) (lf 8265096208204882935862) (lf 171527639580696) (lf 171527639580696)) (node (lf 6241820701) (lf 828740400520232974) (lf 6241820701) (lf 6241820701)) (lf 17248821441)) (node (node (lf 828746454143238280) (lf 9297861658262689251352) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292335) (lf 1130511268139532302) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 936856480001851440) (lf 7852564517) (lf 7852564517)) (lf 3375437))) (node (node (node (lf 9597689991) (lf 92369916723224) (lf 9597689991) (lf 9597689991)) (node (lf 1044928033423917192) (lf 7527091322972686172188) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306155323533) (lf 1153055653616320539) (lf 130306155323533) (lf 130306155323533)) (lf 17248919785)) (node (node (lf 1171471) (lf 1008905279020490804) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 8265060173910305767468) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839052823) (lf 9445795890026731372552) (lf 5839052823) (lf 5839052823)) (lf 2089211)) (node (node (lf 99516339626117) (lf 819747500822282256) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288604825) (lf 1135030264285593696) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510338135) (lf 8560181044298291658772) (lf 6510338135) (lf 6510338135)) (lf 3277079)) (node (node (lf 12819030159) (lf 7822194189957278826520) (lf 12819030159) (lf 12819030159)) (node (lf 680003) (lf 1153059503383511062) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 7674737355146901635140) (lf 7047274535) (lf 7047274535)) (lf 3359067))) (node (node (node (lf 84122371432581) (lf 1143997876692082712) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416805) (lf 9371900838335818137628) (lf 59926672416805) (lf 59926672416805)) (node (lf 12322920488879407022094) (lf 639585917098639368) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 16577880243)) (node (node (lf 5435957263) (lf 138551552901244) (lf 5435957263) (lf 5435957263)) (node (lf 134702591025317) (lf 954868685796442158) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510272597) (lf 8560036924712169029644) (lf 6510272597) (lf 6510272597)) (lf 2089087)) (node (node (lf 10268893319) (lf 7896017190651223769104) (lf 10268893319) (lf 10268893319)) (node (lf 1564851) (lf 9372081019704308629600) (lf 1564851) (lf 1564851)) (node (lf 141302345490641) (lf 7674593222366639472676) (lf 141302345490641) (lf 141302345490641)) (lf 3227943)) (node (node (lf 1466531) (lf 9371756720948718764056) (lf 1466531) (lf 1466531)) (node (lf 712775) (lf 1130517866820010022) (lf 712775) (lf 712775)) (node (lf 15638257833) (lf 8707908146763358076998) (lf 15638257833) (lf 15638257833)) (lf 3309933))))))
set_option maxRecDepth 524288 in
private def p26099 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfe41218d7f1eca35b42a786bf0d763d440db8f549ea3361c6d28da11aa6134418682eb0a46160c048857d163d090e1f085c7007a0fe41fb854f03f609441208243011a022c7a88f691ed61b44268865f0a52129423480b700493dae362868b0b5a1924313866a9ed30cac0e14eb9862e3ae476645b9850216e42218f429ecf1e541624f4583ee3d127b2c05d062a06947ac8f638ef6204c3d3833e9ec300e40464f5f8e4e15b42c447ad904e1eb41ba44018bd210027aec3bd0e520f42797c1f71e5d3d6e1dd81e09eb30c547984f5783f6398a79ccecd0ce61a8c79c878489af06dc04644d389a6147426b4f558c0e02327a9c6b509f13d461f085c707ee0fe40a580251e9f09c405b80e51cfd050e018812b0972073c0a14f4d87c20fe27a5c55303ad3d26294852509e53d1e1ce81d49e8b08bc16387958f2a1dea3aec8130eb93cf61f08f3c9d9b07dc7664f438c12188a192c32507153d0614d80ee9e7f0f8c2e18f3d808611841fb4f3b8d4a16b279cc7b9101d1fbe40a87ef0b2d3cde0fd82429d9b178c7664e9b83723a6a79ac27307153cce0e9816e9e6307dc2f28230849f17ac1274f2f853e08ba38cc57d0e313cb61e48f2b8aea0792203c4070f093ca629284629d830a8411744fb87c63b0227cc4f90a4613ea793c0711d113c9625084f69e4719e42e885ac9c4f0f847134f2186323c72203c7b90fee17ea19ac5f300ca101a199c33306fe0cd278fc037022a3bba75dc1f51d753c760fb85df00b208c23afc3e3080106660fb812b03320c5411881770f02200c3af431180d610120b2c20f02ca0c36188837906193c6e2b585849cc701c47314f19830615cc27b4f1782ae154c2684f158a42146c1e1870e898b1abc2624f1383f2010410d4f11825a059a787c5470b093c3600d80bb1c613c2e36c85410152144c30f82851e13207c3c3c8050f0d1e2e3dd878a9e0f09a41544f058baa088a261c4c30a5d3c0e04a80d29e0315bc0f3424587820f141224eff877e0cb277ec7390b153bee3e0881b0f95388615486db1c4108160fa802f0506081277cc3611def1cec0484ef589fe282a779c50316a53bc604a80ee9ddf025406b4eed9c8e0e2c33f82de9dd70e6c1dd8ed69d7f0dd475f88169c7b38f42974ed9829e3b62774c1fb1dcf17d41224ee58e7a162a771c3b91cf13b861b080908b1b23dc0f888688b17163428d858a9dbf20c43dbc3750f761eda76ec31d1db720ac3d1c8110f453b662a981d89daf0d841e543d387a607c40f789b49dab15bc2c24ed3812a0352768c4a30d01201e40a88069d9f07f413680249d9b0c5c1184ecb87720f2a764c0170b593b1e3ba880990062022762c2d30715202e0fd85f10b591d3e3c9874e8f33202c3cc479590261e52761c42d082a2e4a5eac26b0565207660d82e717a91f5640e88110fa93b0601e83f89d7f209c3d64ebd83ea0812374c6d90dd13aee17385b50066081a75cc33d1d6f1dec40987a68d371a6c37c4eb5886614d422340dd8aea0f2438840d981b2002c06e4e29878238a237dc3bd0dbe1a94392870e8a270e5430f86ec889f15b437d44498892144c2274eb38dba154434886fc8df71b7c39583d5877a1c421e9ca0f03d629b20b8c5550df505ae0b5800d02e102461ea837707a5023e0488009011d3ac602383f4804712a4011801509ee13d42f984049d5f184421c44538132114c06b440980de1022756c6df0d4a1c3c291868088130f8c27885f308113aae2e383f2849f07ec193824f04853aa62da8204898b0f0c38644c1898213142974ea78bd6090a752c2db07153a8e2a784689d431a643694e9f808e05b274ec7710f513a6e09681948e271b7c38947ab90061eaa5e3cbc70a5d3a663b887f49d2f175402483f68f7b1fac3de4771902a1dc23bcc5e91d251d1e3a387789d2b0f8c2014e9387c61012748c5ef0bee0ad2744c3e31d113a3e10580249c4b0dec15c47cf9c4a1f3a746c7c9102d3a2e36f82450be217d43894e898bee1012743c5f504853a160fd82449d07153470a4e81874e384a73fc437013d39f60b0814f004939ee0a5815b004939e613582b89c27154c7094e778a9e133a73ac3e3081139ce1f185f7081139c60fd85f7048939be1ce83d09cdb1c8c392871b16bd39ae1cf83d09cd3154c0ab84d69ccf0d841b189d28f93209c3e4475b90061d6a3fdc80b0ff5399636e86fa9cc717dc12147498e921f3a3eec7ed0fb939863ee87ed0f49397e3d188110f9939762ab839d03b5396e1cd8e449c2f155c70b4e598f3a20443b24e578ab2395a386c6df0e19395e1d581da9cab1e74408881c9ca709ac15a4e5182ca0fc426b4e4f904a205a726c39b0795392e1af83ca9c930d5470d4e4783fa07fc1c54e4584d60a52721c6dd075218fc37e4e2d8db238b23b1c81b0ec5390610483a1051d38fe07681e69c7b04d40f24e3b87ca0f9c2974e3980de101271bc2d31c6b09ac1d0838a9c670e8c0aa81d89c63076c0eb83a302d938be1a681c69c5b15143754e2b82ba0722714c18103c9389e2e883f88f27204c3bd474d8e9a1e4a710ce210e0d3896402882c9c470aa4710c82d0f2320143c8478d904e1e3270fc12d0049387625084d09033206c40c4825904e20921a9c3531c370e641e54e1987420a4270bc0d11c2b0e9c0ed474b8e961da2709c15703b1) (q (ReplayFast.packedGroup 6 0x204c2384d3b86a20cca69ac3f707ea174426847838ade078a265c4cb1c4d1dee0328e9481f306643bd80f9021211ce2098d348213019440940f98212018c032803d0ef6171c1fb843b03321e0c07c84730ca60b1a239c473033134e624589648f07104c67b4109807a1e0c3bd803d0b8e0fdc7a683e104860964042810890a715d40f441098332153c08481c3029607840f18ed50702149404f80250af6214a699c4131b091fe62098d6a8ef706643bd806510291e0e091808a88171d143c1424380c2102c4098243007a108641381988817090c01e806103323a542058d9308423622238c429083e3632121c0610332090c74a8d910ff2096423847f9811a06ec238cd3308e236123bdce95102a066233cc0550ef518862148d388b2b1b5c33c86d4881710542058d8c8b1f17341fb424380c23a5469d808b01e20ce40cc8815104e171c1fb843b0246398c16385eb04850b1e40a84131b0235f469a8d95053e01547a282c70b2a163c2f085e30f2e365c6cd87f90cb21aec3108d9d0dce36626d1c0b3004934ee69d82511b2306640308e95102934ee19c860704b9339639e809088e734ec239410981fe04246724d3b88e211bc69d44739a6a11cc6cb4827883e104c6c4481b8b6217ea003c75b000d205621484131b25204e2f48e749023017c749480d80a23ae20a1c1ab028520161ca8f0a900707ec74547f18dc614ba202c3e108091fb61f08f228fd701747ac47e983ea3aa2289c6d90a251a6e36e869a8fcf121c75a47e58a9e3942377c6d90ddd080e0fa8202840f07d410341d1839607421f6c3d907d908ae0fb822a845f07dc117422d83ee08b23ddc3c51c7d1c2636d87088e0b1b6c38246eb8db21baa376c6d90dd91c1e36d87068ed71eec3b547578f761d5a3d9c7ed0f651f163f687c4893f1fac24f47458fd61d123aac7eb0ea91f0e40287c28f3b20443ce47b190361ec23a1c81b0e851f0640d87c08fa7209c3e9479f904e1e7a3f0c80310191d4e40a87528e83204c3a045978fe2165a28cc7e90a311f7e3f285188fa71f7c28c47b38fce14623d8c7e10a31127e3e9849e86eb1ec41ba47af8f660dd23a1c7af06e9001e3a180068e831d0400347458e8a001a6c5c5ef0ebd35fe2a68ed49adb0174798431187c60c4269bc1f91e09327e3708ed0840b16ec1024beb87ca3aba0b8c6dd02e1203e1f08eb08fef0ee472643d58dbe0f52388c3e11d551a06370868084eb07f413a470b8dbe1c2a387c6df0e1d1be636f8710848307ec120443987ca10e2111c1f9044508860fc8220843b07e410e421f83f2087a11fc1fb047d0fd61f083f487f70f841fd46158dc6185237bc6dd0df11bd636e86f685bf1b7437a41ff83fe0b7a255c3e70955086e0fc821a8dfb1b7437e47b9872e38b21fbc3e107ed0fce1f083f2865701b4195424f80da093a06ec6df01b913be0388e7089d30f8474b44558aaa390a202c45b07ed100e0d9833e833306646c8433582f200920ccc3e3193e0cd403081990806101427484ef0b3217bc22a8d8a8f6b038c0124455993e0f8c0cc85f917d600f427d83f70a9e14bc22a86688f0b093469b42998cf21ada149c29306f60a6219ac335193e36440318e88866b35b419a8d7e8b2314641ba87b50fcd0cd664f8d9100ca0cd418c8da30be63a4a19acd91066a327c03281990bbe3c743c287b90fee203c74981990be616446d14d8b8846362a19ac3e3193e136427083351b453a9e0328e878bde3a4a731c5cd1e7938de1df8e368ed31da41ba87b58fda1ed271cc51d09e536961e281e69b43065400d80ee9b23364420c81989b3f002c077432b83f60cac743424583f609140f04d878aae3c322c8c6a30b2217ea6c1c0711ce5131e098852e8987131c2614d5380da07ec1958ee6993f06642178c9e9a6f07ec69b47e383ee3b023ecc5190fb220443f14d37864e398a3bdc5df1e5d08ce04c852e846301ac73a41998466367c2f483e31a6e1dec02c81991b3e1b0c6d185e303ee0c643648da10ce61384351880d10061e04118474f837a3d8203bc74f00ed34de71c8d6c8ef7367c11985e907c61dec6bf4b418a9e1342200c5e907f30f8c1fc41998466367c2f483e303320fe6032840483332d046bf8d8704660f8c6cf8c9f00a234dc004806f1ada0c542008da30bc613842128d830332362c6d08d530b8e132c1fc44019a6e005c0048c9f1b3e08cc2f483e317d610946c585c707f20fdc2a7840109ce13b4353852f086a16b2200c23307c610046cf4d8380a2178c79c4d3784661de46cf4b419b3e08cc48dc5e907c61dee03884048467367c6c8877b009a2d0464f806100c6017c6b68d7f1a6e07dc2f2891b1b0e1b0c3648da31b42137c18c86730d462034401878104660a7c6c1491b9682246c64f4b418836364248dc77b00c635fc0308d6d1eca36423fcc8150ff11dee6c88d9f0ef61b2c3618da51b46106c20684dd193e362c12c803d011a06ec1a88d6d09f2162c2be8b4112360c647538d7e8ef736446cf840d1b16106c64f803d1b0e1dec2f585e70c0235fc6d1808d00ba0c5c76681971ec51dee2068d8b07c2367c2e3841b193e00f41fc8d87048635fc02e85e51ea2368c26e83171d9a1e143bd87b91026203c3d386a30ce636842658d53035e0cfa7a8cd871b3e10346c585c707c2106c64f803d07ee) (ReplayFast.packedGroup 6 0x60c0f2508f857e0ed43228e20a11b0f040c781e0a11703340ee508980f60492843c3ab0ded42162a08f91206140be2ac902ea0d7156483550838ab20eac39686f6a1030214093507f8ab20eac3968e64a0fb174c11150718ab241c21e3c3c705771ab42b8870e856f0aec1c082b6a0f7055c7a5504d8746413283cc49d0fa541de39390738c9e41ca83ac157099d41ce1e386f8a0e30554835506f818e395a836c72f0b1541ae1d581d8a0d319141544f9984ce3e62833c0c703ad419639c85868e570ef43959052a08f152c8234e238c8a388c384506387720ad2402c269057e2012830c68505e1417e1af8ef6a0bb0d8c82dc731079d3fde395839f0a963fdc37b505986c61cf41e7503986c640e282bc39f1cc9415628e84f6a0a70e641aa83cea0a301a411f504f8ada161a826c15503a9412e2e7821e8e9b0aa43a6847ca0930ee4724482387263e9c342876b104640c2823c7371cc9411633e84aa843b173c10e50438d5e1c3a820c3391ded0b8e17181d09ebf124c2a48f5ea07f151c7d4503d8272075281dc235056940e61ce83cea06f174c2e786fc9cbb031c72e50358c6a05c238fc39f077a1c7c1e850338aa20e7c39a8fb4a063187c2a086eea05f0eac732502d8ada1c8c2c345138a82144a815c3ab1c2540a636084f8a04f1a147fd50258ba61b4a811c08506ca40863038264a03f10cc225501d8a9a1c8c2b684970b11406e11d8efe8e8b1d142cb46298c6618a42d6460f876e183a80cc73b1f79405e1c886850dd5405610482d5060d404e3988090a0230ff4279500f8182403a399c3a90e65403e05a8024a01b1494234500b8b9a3d32730ce610639402621986ed200f3e542224edb863a3b6c38250058e723f9a801c0c9024d400621984449fff05742684ffd8e4e3f9a18dc22506353fee1c88e550dd51cce2a587329ff3129409b47338e663f727fbc3bd0ada0f3c35e870e9feb1bc41484ff384120c227f8c39b1f613fbe25084f49fdb03140ea4feb8e763f7a7f4c36319c93f9e24b858a9fcb10cc23e4fe382ba0c2a7f0c07d04c93f7e1b180909fbb18dc7324fdb8e760f427ecc6391faf032414a4fd58ade38a27d9c6db0d420b347d94fd386960f3a7e8c39f1f613e8e1e28fa29f9f17cc3af4fcd8e7a0f427e5c56908663f1a7e4c6450e0d3f067e084789cab39541784fc78e0e1f3c23e4fc5870a0a427e1c73d1f790fa61f48139099d3f063e787089f7f058c0ec4fbd86ae02427ddc7c5105d3ee634986f69f6f1ecc4174fb58d221bda7d9cedf0e113ec61dc83d09f5f1a843824fad8e7a3e82172c2e503a13eae16687ac9f5315ac2c34fa7871a14ec0568fa5828207427d1c0e91e013e862a385869f3f0d7c0484f9d8e7a3b827cdc0e905713e6611282b48e9b1d343e84f978be60fe27cac7c510413e4e30f8513015a3e4640f87c308953e3e06281da9f1b13442668f8b808e163a7bbc0451eed386e1db83431c353e2611a82b29f0f172410e4f858a9a076a7c1c06f1d293e062e08f0a9eff172401d821e9efb3ce41748e9c9c3f019c70f4f7b8bca08ba7bcc12f03fd389e0348e269eef04c40b34f758ae607923d7c2a90f221eba7b9c06b1d0d3cce01f8f3302de391c6d142c1853e0b027b2c5d51ec93d460228f509ee315cc0f3467b8cf607fa799c03f1e653dbe02183f49edb16d47854f6b8baa01241fd427584ea0e2a309c61304e93da609682fd02d93d960248f4c8eb71d6c1034f638b8e1012265c0470995101602184049ec3112c7acc7c30fbd3d562df8f0a9d53092c75447e38bc21f8a7a8c2550b920bf41104f3985d23ce27a0c06f0ef13cf62f483109e7316fc1034f31886a1852791c2d306613a7674e833c8eb71d6c0a24f1d8bee0902786c1191b3f367c0444f0b805e09f475e4e3f9c7e1dba782c5d304413b9e28d84f69dab16647494ed187423912760c0c908cd05f60be81369d733a1c3344eb580c206ec0464eb184ae00ec0318ea89d5f172410f47559d0e1de433447518ee61e641644593812609f4017805303ea04ac0e780af0ea21d543a087770b263af22c2c5230b093aae02a829f0bbe3d12754c5eb0b9238de79b8241044238dc10f4e978baa0882745c39b07963a261c082949ce7175410f4e7180ca022a728c7710fea17ea3adc75b0ee9393601e808a86670ce419983151549390e0aa83a30aae0762236c7a10639119e233851f08d938fe3c98f41045d38b631c86689c4f0ac46bec5f11d091ed609687b48c1f0d241e5428b87160a2c3078d7c9b3709cc2d64d7d812e09d2699c3bb07a1209e34c84cc902b152c16f47f986f6076a3b6c3b9079d11ce1e484718aea079a163c151026d090e01e81f38b8e0fda07cc0f90332090c0f98472848711c401e80631ce60234128881483e703e40f9819904861dec40a87f9033215ec0cf86cb0d86162c4138a2283e70664121877b1a661fe4163841301fe0674029857b1afa07cc18a829f0eda36663c9822a9b2f07841e083c5047d36461ce81d88c430b5409b40f9833211c40cc80f908e711cc03288130c410b1e2098d80848b0944031808a81f303e4731803703321dec40a85c707ee10ec0cc8243102a0b1c03185eb04890b1e07f82c69b1b0b6409b4d858aae075a07cc0f908e206626b5c4cf0a521192413c4df09c2366a238c82700ca))) (q (q (ReplayFast.packedGroup 6 0x1b4159513d8dc244f28f2c03f00820c322f8c2b9056617c479b50cb874a1a4c86551e3879245728eec00901dd184e04d8612a117155c1d1908a83270f040c950438d32154c8ee43c38786410a8f0c3070ba60c2a8efc3b501c219142b4848908661d32893c2d3224d464e8c98b02a3bb058c70e51478612173c8a34e238ad2388a8c9c2bf15ad1d160ac9192844f08a41138744a3b71c948a9506984d20ed40709068a3b30eec0f351d787620ed45a151d58c0e19ba8e9c3bb1c9146e68dc8330a3a3192c38651cf8c6e1bf28e6c4a909e93f1e2b48fc6a3570e8410991aaa3970eec1e751c98ae606440f451c78a4a02e404f51c58bfa1b528a4c4a70d4e1a348a451c385a60cb26a0ccad00be35028e0c1e500ce079a8dfc3a102be032c0ea51bd902e20947d74087806e021a2ffc5ff0b5946ee01b8088a37317d4034824081e703cc68951b7895614ba17bc2f7071546d63cf8760a36701840ca51b1847a0ad28d7c0631e6d0d4e1dd8352a35b099412e80631dd135f60318d7c9c6b0f1471a51198c6644628d5c0cb051d0aae32282aa83271ad40c983308557038415551a98322078a8d3cec70d0d11c62ba83c908e146963499082a3470e948d0c72d2069467e0c181c2a33b1a640ae830ca33717b435b40f381e632e28ccc72d0c6e43a28cbc69704220c328cac6390525430606e86472181464e107830ca3230e0414b518f82b20c1a7e4c5691f91463602184cea2c30f242ba9160a317017c03381c0a3130fac683518789220fac22451858a3a14a423551838c0e199a8c0c15d05aa45c28bfc64f01b9403628d900ca2fb18e4769517b8dc609bc1c542158742085434b8308866b05fc19a517980be022a8bbc697061945d639084c4a2e7185c377517182f23fe28b7c48d07fe11ea8b6c607041209728b5c2d51c694536076914ca2d336d46bc83151bb5459e28991659f2a44b2845c15f2115458e06f836ea2c34574826515f84263b4a8aec1e7012a44da8adc5751c51456604d9136a2af05340af8024a2ab1c848a9c6af21dd454673984d2a25b150430f912c90070e841c282f7051d11c6401806908e1368687786af1b41366e1c2837b1b35453e1c2837b061145360758024a2970524012514985ae1a028a3c3090616011410f47c58a82151453b4789857e09a41ca85410c3e02a414287890f8a407a8a2c2b5228a0ae28a1c1d92286076a6cdce471b360e2a757c0411d5d45160348f36a28700fc06b514183b6076401f8eeea27f082412f513d85ae0e2a89dc26f0b5944e689b809b012a0a5289bc1e503ce019c07743fb80860fea6d0c575079243bc0f281e70d5a019c6d0513580360652899c67d0b5944c6031823ea25f15d41e48712a20b154c882512d8152407e244901e850b187c142512b84de3cc2894c64301b9449e1e0838aa24b08e412e512384de18527dfc3a31f7d44860ae84d2a23f1aa435985ac850b02a4142511da22a199a88dc3a303b144661d08215222f09ac14851158c9219342d64d878016361a82ec39f20b9444e2509074a13b121c84e508f8ad2423a797c0551e5d127e1ef849e9f5f0ecc7d750e9874a43a2888c06521ad3dee02e8f7aa02f14f480b5031872a40c27c7c3a71f1d3efe2a98fbea21f0eec78050e1873a384a1b6c5cf06d90be617c90e09ce701247395047873e411a843c559210d3dfe12b8f7e9a6f012469b510d87764242885c56f0b0d44262748e63051d441e0ed90a501ad44160ec81db012a39f2881c16103b9440611a8efe9f5f159c7d745838a92124c2c150ff818a413287ec2370c9a394a87dc72907a943e6063907aa1ef193c87ac72101b943ce1c083770521001e049802d000d39ae39a8e6aa1e315bc39f85889f130efc7c450ef8aea0f243874519886614ec28c50ed8a36148c7ffc6991ffd43ae0c083c1065943a634986f4a1cf0e7c1dd905c9f8b0e847e283089fe70e841ad82091f8a3fca872c38106ee18e414a50e38aae076a0b8c63f02e13cee3558f3aa1830f242ba80dd0e1e192c79d4853841209921b7c3c910a50db6020828d04450c862e590c0863f0c841b7831e86d70db41b587dea1c304bc33d50df892a091286ec061025a06dc0ca50db806a170475e4ec980323b224a4d0db126e04f44a450db828204fc49850d988b213a23adc5bf05da1d6a86bc11b006e022a86ac545072e1bb278ec0711e39434e7b690b5a16a0b12868c29f15113d9e1508f670fc5051618a8a90800f001c0a250cf89d2116414a50cd8d5a13ca85ec5cd007a42f2865c71b0ded43261748a8a81631d4c05850c78d121a0203bc05100ee1f8a182c045060943167b98120a187011c78850c18c16202a85fc5cd217b11641fb50bb8b46190285cc3171531164e0838592a16f024c07b80b0a16b1dc43cb50b38542178402882c50f2a08ba5e3c2a1178d42c632d825e8d3715441d2869aa15f08d41a682628c4f189c31885aca15b17342e584cca15715cc35a819309ed42a639683ab0ab2421c73286892135429e2a9809d012a14bc1be81daa14b395c01f906aa14706340c88024a143158c36d81cb0a721ec2182c30520f9427e13882b8a13b14d480f509b8c5e18942d6508f84d203848475099878215cc0c981e4a12f157c2b18b5ca12b0f040c081e0a12715cc0c181e28fb71d243ed50918ae6) (ReplayFast.packedGroup 6 0x4aca990c009007a32e420d87791bb14c6e02f808881e701cc79e80f29bab180c2f384691f9e1de421a86a71d911f663ec84e49a8b11dc6a24dd38d861afc6e985e7263537466ea840d1ba14c7e6f6840d1bf937c66f8840d1c093b1e7638206a63b20a43b181d0a63710342128cb907f23762988cdb3081a36b264dcc9b081a3272708d3111c214c663de83eca62f153c26653158332383c1748ddaa627360c35a8f56a62312dc6f8530f87324b6c1e7530d8a8e1334985c5230b0d363e6ce840d1b1d4c261cf86f4a60f151c70e5235859a48d2982c39f0e6e0f427f1c2d3068a3f8a981c39b0c1d4c061e2857508e607940bc914ca5ff18d497c52fd873e1cd481a52fb8bd21d7a0b8c72d02e14be63969224a2db0d6c8b650758aa641d2943c3a9250d184e1a686128e8b0d643a252f7873a472a8b8c14b22e11f1629b87c49f930ed47e452f58a8e442a7d9c3b31f650cce0b983328f6b019c3da52f38a16282a978c3b315e54bbe2828aaca5930f8c0fd92c8a5db0c2426583069ea70e54375418983123d4a975c50516b945460ae869922a24672974c513148946761ae919ca5cf004c00480da921b1414285890c82fb05240be52e58bee16b2971cb5509fe2d6a970c04307ed0fee23083faa5bf01bc0f152dd8a52147c26852db86fe0ddc18452d98036003406b4169826205a28afc3a10522457c14a46fd8ab21bf28f2d1e51da54b5e0ae81c4858f129416352d5a2ae0762969cf6508cd49961f185f324ca39d2968d1e51ddd4b3e49c92cd8a1a262a0bec4a902f94b2e52282bf14a14b262fb8626a58f13a41f9880f0ba20c32962c5591cae025488352c383e207bc4d652bfa57e0fd2960d2c11416141c5a852c18a1a13fc50645338a7214d42998a72a57f0e8c0af804303a94af62aa8462a5770d740e452b3834601da900c1f925650b5690080da8187030c01242c785aa0b1a0bec2d502f942ee2cc90ba85ff0bf417f52b992c207bc51952b7a25e0f2495ac40903c9452e01f914aa56707ec12d52b1801e036a957c5cd07e50fee2e683faa55b00e48a5808ca557019401d808aa55315dc1e9894b03da24e2953c2d5029204da952c06700d2470a951c0a714894a8615f8b0085ff13a417f84d2a53f14dc29a8b4ca5372a4c94d8a8ca1c7031c871529d820a01da94dc2bf12c12da629b85350a662da294cc51d026d44d60099134a10b187c1ca9084a52f154c7c75205802a00240b7468b8d16481294ac085024948962a89224a52739cc10e8f1308cd4a4673d81c886930d24048528f859a498a889c55322254a3669b82230b9e118a194c32907153bb61578eeca32f0d6c8cb52858196054c0ea432986524a12079c0f31a89477600591dca51706ec0f251339c7644cc297528983fe0e2a943c63d0d1e1bd2942c1330cfd083e1ac820f0106096a33fc67f03fd497e2b480e124bd3e961c78fa4a5070d940e3526da0d6051c93690949f4b14fc7d2423f847e44c403681bea5031544266527f8b961a72937c55702a649ba309c17b0c2549f634c8fe2a4f7061c93cc05f038d3b763228edca4ef00dc0df52758d060b7a881c553074e032c8814f3587663cd2939c5731e493f4e1cf83b71fa549c6022828ea4df03340eb510185b24402936d0a5229949ae72b90a5220e3bbc84f4e559caa4972932c6a724c949a635384a709e5499e35386b10c5149963588626a0270d7c80951df84d20afc8ef526384d20e343a15261873a34ca92fc645247549761c886eea2030d3c880525b86760bc292cd06b214a05b20b8c3a902e1495e1d4838aa4ab08d41a690eaa4a708341495251841a09722ffc6050bfd493e1b2924d8c0e098a3c7c01b002a03ba025c3f100951d3619d831c8a2b0e6c91142a985521d343c785150e853eae1d88faaa4470ef43929222a49718dc78286f49dbb0ecc79a86a102ea3b7214cc6d505321b5a924c4cf09a21a541fb5247a48e042c0878c7ca48f349c0828cdaa48b1a1429e813f1ff53cd62b38f34a487082c0418264a48307e40fd825ca47f083434e523d8d6a1b527e9c7311fa53ed62a88fb4a47710cc244847ca4731cc491152378416033c1494e4b8776392a91ac175243948ce1dd923187360f42917c63505bd102e1ed840a84f31f0c13c901e8c77155431d507d84ba41f4131522d8d221b4231dc63b24571a3c16f52298bd216b2913c6910dad489634882dea4470d841e643758f3a0dd2205c05d08163dea910cf89070a440290fc7290121184e16c9100855f0abc309507d807641f290ec3b30d423b747d7521b8e5245fa8dcd095030246e4875521984d6391490bc291008248562e48220a0c3050483052138d2a1b5a908c5450282409a907c4a11e3148360bc81fea417179c35b4e9780923a5a904c01502cd481e02f80eea40b1a542d64f05852a0a440208f04a4071fc47644fb9874a3ee2900c041007e0c1a8ffc71d22fd47f61dc8e6aa3f70e941ab905a81a7007c00880d2a31f083c8c751f9807a119a8f0d1e100760c1a8fbc4491f2a144a8fac3991d9547ce13880bb1cfd47c62848b58a03739cc233418f831e406a8f7d167169540c68b29030a3db01b415b41fd83fa07ec15a51e1860e478410f4f099e120a1a11bc237056d3cd635087089dff1b8c79a42ad855a3bfa8f5c18f031600928f4c5f123cf)) (q (ReplayFast.packedGroup 6 0x3a9c24b849301b2196c32e80630832108c68a803d07ee39342e8824d0dad0716031803b0492022a0d7c0fd0ea23af20bbcc6d1d4e04020a2c0631c4e0ac47ea8d9e8203106468440f38836125c24980d90cb603cc2f78e870ebe004c004856b17d610bc5d884251a320fd41fb84c301ef174498340f3885e347a03bc5df0bf61fcc3c98f2f1ef6319c7b98c7280b71cec1ab876c809f12dc2de8686809b15bc1dd81e48093018401c84d68053013407b8cd68007181c30186bb0bce1afc00180110012003c0148047007a012498982411e6e040488f86610cb609cc798861525ba1c42024c6bf01e6000c0148047007a01dc35d86c300920c34021802700120514330865b0526013c02d817719c6337c65682e904fe2a2a0bbc41b1b9236cc692929d1c0d051603b830d020210240e289c7262a10ac67182e919410406080841b085637f2080ccdb0826335a03bc1b5035e325202dcca108363672014c0030012179c35f80291d26016602d8dfd083e3792014c003005200dc330803b05261aec3618039061a134c00480f30d7e013c6c7805900ee0b9c1748d6880ef2a7c545827f1c2101666e4840d1b85013e2f38e928053179c00180090d7e013402c8e9301ed000e30185e70d7e000c014804f0cb61aec079817700b203dc79e80772626102415b84251be636b46e18d7105460c5454886b51f9d03de2128de480ef10946a440598cb603cc35f8cd71e7a33846568c870546102464c8fcf1e4e1ad465282b70289013e0278cc9083e336a027c42b084a37b2014c60307ee1afc2f386bb01e6000c0bb8059085606d4027845908c2194c6fe8dcb248e349c706891b005201dc6da404f8c063d341fb854f01e61b0c35d86bf009e3d8c32d849508a203dc6e48e051a4a381c0148281020a01dc6d9832b12b224cc14992d7242903de30185e71f9e1de435384e709da480a027cdfd12c6372c335840912363dcc6bc91691b6a0cf46a7804f0f4e0a7c6cc40598d7e335c35f891b194a102464c80590c063d341fb854f195a03dc22c8f3f0ca618e463e924719c2412c7b3827d194103de35f8ca501e632b42048c99062a01643018cdf01ee3dcc32d8c8719b6375414f810104561dfc3cc82c504ee09fc7578ca081ef32b4652866b19c2101479e8495054231f464382b701ee256a0bbc04d07c23d341fb84ad0876104c20d8ce319b63d8c85f865b18fa337c6568ce1050216dc30486230ffa200440487471e1632840fc9215043e0b841d08687052a19c489d404d881a106c664400381e61b0c35d86bf0006013402d86610cb610346f98091036610346e18c2f1bea0ff46f88177242a3ac417093110682017475b87e2848b017415087e30f2a0b0a0bbcd8f04fe0ba45468fc51535016e1fe8413263d013600185e70d7e01341fc8de5083e4c7c32d90d70236372402f80631a9a0adc6d9829f01fa256a026c0030d761afc0268de51c1234942de841f096e00c498f86610cb637247028e070b72110c98c87fe809b179c1fc40038c061b0c35f83e11e9a0fdc2a7800309be013424a817700b601946ea9265003a02443ae4177892a153c30185e70d7e18e4234866b052610d40fc817680b71afc35d8e090c06179c1fb804d092a3d341f080f31efe016c17485bf1a4a00bc2a784ad1e721dd440486870ce209148ce808d002e3b24313843508d109164518a8b0c4e0a0c702404d8c063d3407986bb0d7e39c41228e4d011e45e46d98d4d1c1234940268061032e35dc18a87a91efe22123d4c0f3062a07dc35f8d250c061aec0cb8e090f520884442c05b005e3df23d4c197095a0b841d0815d1fc63584453812b000d137e001860307ee3d3435f8f630f52016c7bf92150192137c738808f22f235346fe90ed0202160c69c47a98006180c1fb846101e61aec35f87a904ee032473882451c9a023c6d98e091c0a01840cb85b705d235dc10183151d391ea60018f630c063d3407986bb0d7e1ea4738808f1c1237f48a882e9091a25723d4c60307ee118436186bf016e024426f875d034a38123aec60307ee3d342a783e10d760194084808d1c3a22a473d44df8802372202dc4011b39000e30183f701e61b0c35d86bf00b63d8c2098e0f12c6137c0cc8f7f0192000a26fcf6308c2382c00180c91b9602440d2c27f1519000e1228e4d011e01840cb8d7922d2137c00141779e764854768865080b7180c1fb8f4d00e6179c36186bb0d7e104c0bb805b01e20914726808f22f2005c0d290bd0cb6114415b875d02ba088404882932536350407a8d0e8ebb153c5a08e1d0a4614ac25191331e620e141c0832d0df21ada0d2cd2701ea353a0bbc60307ee3d342a783e10bce1b0c35d86bf00c23934046849521f206dc69389631ac62d0496e81cf094611a4313863922a2221202dc0f30d86179c35f895f1af2069426f805b062646bc8b4405b8d7e1aec361860312c635e470780f30007016c625833d0f521e9c3b887930eba1fac0bb8db500063ac479c819892c70b84110931492bf180c1fb80f30d7e437c32d849522f2258c4af8d7b08ee34c24afc4df12bd258e6db84771a79257e18a89630d6a257a079c6030d861afc6e9860726420fdc0798cb9080237642098ddb0cb612546ee91791a8903ce215841b1bb63764202865b0812246c0798d131b7637746b78da70052) (ReplayFast.packedGroup 6 0x792400c3e307ce43323ffc433200d1ff61e487290f530e641e845198ed614623d3c3e307c210ac3cac41b1bbd1dfe33082928ef30c5c150822c809f16fc01a8ec7009d1d76031874e8e8f0e747d846bf8a9a442a22fc45f1bfd1ace1408f668bbb3a5c34c8f648bab0a6c2ee45c985360a8478e8b8a8b7b3c9c2de4255822a079a016c05f005906be3e4925e81e72acc55787171561001e2e486b301e6179c2f581af1d2e0b847b2800704aa149c1c183870a5617547a8815d065e13cc35f874708362e7a3a3c41b171e2e2c26e81b3062e281235fcb9318762ff460b81b110191ace003825509cd1756290852b0d3213422e4c5c9000e09542e7c5b9172d172612a80070b6310bc27644df87a64aa44c7440b9d862e5420e8c30847f17f42d6402d80c207a2003c00700c2017c1c1852703d1001e01d8255035e001c04583e109be1142003c1af0076022c1c4852d000e00b42d8421b862a2a8a016d0d70232027a003c1af007602340cb808b04aa0e241be8383070e14ac0fc8025025216c486b811904360b849568137037605ec8f085f1052a08fc85e802d17fa2eac5e08c1f17a207dc02a83d9000d00b62068ba9177e2fec6048bcf005a024c0fb829f081516c60d7803b011a0954290852b08a23a5c7ff8f6488a3114420f840d1861114660f8413184109562d88451035e00ec032808d25560f8c1c4852d03f209548888119013e009410d817d0ef5086e0d7838906fa086c11085cf052909562e485b108a2095423785b108a206bc955838906fa175212ac1af255609541c4837d184617567398fd909d116c62e48255085e308c12a81f90baa19c460081af0b6239ca228c5c9172217540d78e7304aa2e5c1c4837d08522e5486c84508b93108c12a8425172e019476a81af04aa10945cb806500764aac1f181f90ce2088460085c90ca7107c62045c983ee0b84046819707b20e24296811902362f145d8809f00aa0094956812917a6001e25c800684ab07e42e484fa84970ad41508a90835f0954793865304aa092c0d78b93085e30ca338c6e30dc20f8c972466b96ba1914580465384aa092c0d7841b08322e5a311c0451ed113b620c8b9284ab188c0d784ed04aa0d6c1c4837d084610a45c88b950baa10148678d368ca310a45ca4623885e09522f6cc0d0cf21f8c6228c311ee62f0a2eec6e30dbe08aa2dec6e307120e0c36f85ef1ee60acc328425589da0d6c12a81af172e16f42128c228b7b34dc60085b10b73106c61945b184ee03cc2ea8051181e17bc62785b117621014620810f1ecd16c607985ef189e09dc0288c0f020a3d9a27dc6e30dc20f8c91444ed835e4932273c4e71722106c60f44e7881a10945c944d78832305a237c423085230820d7c45909ae11bc20483e3035e094c12482570dc61b840fc86d30ba616b42f7838907060ad41c3832f06fa3b5c2118c2b17f630546048c27062e0a8457944d7871211bc07985ef007617541fb84fb04a6102412b837d09ce42f4202829509ad139e71684d79d42088a237c24904a606bc237847701e6149c29586b109e511be23784d689bf149c1c1846089af0e1c1c1832f07120df423b85d50832305c6058bfd18760c5c2148c31217a10141e58c35052a2eac1408ac888df11dc23780f288ef10642118c1e88df00ec1c4837d0a4214ac2cc8419084610a43598c1f186243747b290bd080a134414a8699044511462028294880742f462b41af84a6092412b8389070630646008c0f08a230cc201831718a6135c2cc85ed056a313c1508c0f08de11dc2068c41178a308c08c8405035d100e2018c1889af03cc2068c2288c304640f34403980230cc6b687810f56100a228c257181e0924600825308a21184150829f189e3dcc5e24461980230645ed8315070e0e0c196838909ae3dcc15a846089af300460c8bdb062a0e1c1c1832d07120acc230c37d0706135a228c46104ae09246008253183210246298317070e0e0c197838906fa114415a84d787962bca230c257181e092460082a1189e1146204845088b3149c1c181e488a3094c1f182570dc61b840fc85ef204a16b219ec5270706079a115c5ef0ca106be5d8837d07060f2c0838970828b17b432840f38dc61b840fc83e10baa16b203bc5dd0bbe2ff202bcc35217a30c2013c493092e197432b865b01b203cc03b8c771d4e347c0a28ced00ae03646948d0d19f209fc2dd8d2d035e3444013822b1a320fdc1fa85d10a8e34ac16f86e705d22b649878ac68457436c3b9879901fa0b220d7cd0d0456009e01381ae845708ac67f8063049a022a115cd0d044a1794797877d0ee2080c75e90db05c200cc68c8cf1067a06f490440579a1a125c0e28cff19da0a7c2f2805701fa3d120a2c65b00ee125c24980d901e631dc7538d1f0cba017c0a2833d043f103468c41779c7e436a03bc0f3092e124c06c865702ee087c03b8c671ee608aa03bcc790b6201dc115c41918e501de7938c6b053e01da10fc4970926036432d865d1d4e087c115805f067a101e20c84231a290cf6274803d07ee0fd472680890ba2151c12e81bd05874c2c268422b843e3a9c24b849301b203cc0bb86570456101c01e83f7067a16bc6908d010bba0b0a203c451081e101c67d445199fa101e07e8eaa867b16c4753841919fa177c161c4070cf108ae20c8cea843f)))) (q (q (q (ReplayFast.packedGroup 6 0x183c79b8da880b30f8c1f0811b1a2a04646de80f11bc201642738d8880b30f841f18d471b7a03c46f082491d5636a2018c04f0052167c1f180190022108c0188089011a03c408c811b1b8a352c68f80591b620a7c0688d9304a6375c0d9886d10ca1fdc8fa822281a309f485a8f8080b30f8c68f8dc5049a09246eb8d93036609f4436886107360f2c01ac381051d00c61f184231866013c01485a70b3e006400880351b2600c408c80851b8a352c45582211c6e41246d8829f114100c621180290b3e0f8c00881c50062088c02c88471192034472180d3111a029468f40d19192211c1f18011003e23b406b80a91a3d0166008801901160e64725403187c6108c6e28db100220064014808b00620e6c725405387722f52018c3e30846211c01881071a3d00c642383e3084600c46eb802907c20f9c02980d100b2357c73b84b911e1016644683e3036e35d40f7831511f63f54473405380220f841f3801f11da03541f5907511e100d61f184230062375c619804f0052004400f85c1006a014c6d880591b8a050c423812b1a3e090413b90db0eee1ef412288ed01aa0fac74088f0848b10ec22e83ed1c76142c2b788fa84830f8c008801f048a23220a1c3e3084600a40188dd700a636c4008804f00b237142e0801f0286090413b824584fe117c06b4241802200d42e083e3084630cc00f90db0eee1ef404883e50482234406b850b08760fb2120c5a700321fdc9818e8482870f8c6e28d1f04fa3c2c3b98799059204ae1f181071b8901662d383e30032046c0428dc51a3e22ac120827d0fee2272018c423009e00a41f1801900220d940458dc507c6046408d80850062352a029c2250402108c027802907c60064008833900a61dcc3cc8dc504ba022c86b80f10232347c6a5827d0581014e19c822507c6108c02780291b8a08041f180191f02097486b8d1e809f0f8c02786bb081a108c20f8df6809f00a41f1801900220f84029840d083e016412b82590842374401a804f0112065c0a18f391bf21b140954143802200640148053081a107c02c82570842013c04483e307c209646e882511b5e1dd43d58197067e0d0418a82e71ae606dc6ae404f84b202141f083e31ba206cc43680910e2a013a02cc0290032004402c405380520064008805300b3022c0468197200a3fac426405380a60164014808507c6014c1f0802904b2373c6ef857b036621e4772886c80b30f841f18dbd1bbe15ec08888471dca215a029c3e307c2014c2098029048a09646e88019002201640a1808880b30f8c1f08059005202142c5857d036621e2122c05300520064008808d0dce050e0cb812b8b1602444264053805200640088053011a065c39d87391099014e1f084130cbe37a432c8deb005236fc12b8251084236ac13f824480630f8c68f80930062167c1eb80190022023475a874f1aea357c0a180530256073c2c987591b261d04110904d10691b260148259005200643a780111d6a022c1f183e10d921b0c24b84d309f220023d3c54d0b0d1d466e284231b791b9e008801900520f8c1f08eb50e9e1b2436184f909a6162c40046bb87c60f8435d8de10852377a35dc4190826379a2b8c3c52121145628d81d889cf09f43a88f6c88430f8c1f0842083130e6c7ae40298a2a0f8c1f087a703120694332802909ce181c45e88b90e2e141445f8571116514561f083e30312069427385150c0e22c428588b8834b106c21784251bc106263d381890cca21420c4c1890a2a0f8c1f087a709ce167c00883e71002214433086070dce43a411086bb193613cc28d8e6520ae0ea443a840d198206946534875999e0694654485187c60f844af876d881a106465f46e789ce062428a87a70cc2181c9848aaf0a1622c228ac69110a106263d384e7031214544978571123e0f8c1f080dd0cb60ffc4af451589ce062449583e307c200a43d38515081a106465f86610cb6330466186e70e02331435d8cc68a2b0f8c1f08cbb08463334330865b199e3344373870119a61aec66a4189831214543b683e307c200a438b88be8edb1db42b885050a223f7c43a476d87c60f840148717120615c428288f48a2b22f40c4c3e307c200a42d3859f00320044282850b0a22181c48686d70daa145448a892310fa1a640c488ff249e0994742822307361db228ac6070b4e167c00c80110e2e244413282630a2a249c48c923d0d323a147f882228a2b167c008851524460e64111491192061ab447a490d86ca0d84436485187c20f9c9404801921a247c28089108ae315c4400484d87ce23ec43685050afa23d40018f188aff0ffc33544e787c215fc20d840d07c6139c3d383e5083232fc1f38497194e2134423809107fe21442b586c309e5213624b849307c2004407e810719062134638495f997620e62118ccc8aff1e9c1f083e309ce0f943d3857f092e0f8c1f08425036236f408688471fd220e22bfc3e307c21e9c24b84e7197632a44af857f108e21447f485091071257e1f184970926004407e8107190a31cc426c6bf1da5212e35f80d48aff40fc2b5884d1c760fac2a4884a87cb0f941f3857f0b0214ba027c3e307c2377c2118df700b21b140018df91bf60ba4339804e8f4f1e9c1f183e1123632ec2098cbc9237107c453c40d19951e9e21287a680b70e6402d48858a8a401c86a4809878a) (ReplayFast.packedGroup 6 0x149c945402d80e2149c1c1802d0006096419980711d720a94293803d06ca02241c1852b0d820d3c279825521ba079212ac5210a4e00f42968383053e095423442a5807a149c1c1928b01190a7e290852b1a6908ae2148bfe818714b429385210a560a7c5e3407184b201c42058c41172e105c6194071866609640018007079a01c408780c317da09fc626410f800e2e2413f8b988187000c12c8333079a01c421686e7188501c60038071018606645ca85b500561fa43b887f50bf6176c15240c3879a030c7b98668818701c419b842d1e4e2e0c00383890706097c15990d1171501c606183cd000e1b8c36f8bed188231345cb85bb021e00ac75e87730ff61e64162829b00e210ec7a1822b189d01c60088043066e0df41fb83f50b4216640388bc500d6025488280da80e30a6c14f8c0100e212e2061c3cd066e14b429084690212030c6208c4d172e2ec421f810f12d6431433440c38852030a084c00708de04245f7446f84fe09f45d940c387fa001c0cc8b95175e04147b680c30ede0a6c3c9846f17fe01c42fb84b99e3a0d3c742446f80a217b21e6c337000e1b8c37086dd0b9a398c32086552592097c1e6846f03322e545d78c4517fe041415080c288df0e241c182b508de10b45c5446f800e11bc25c842d171112e613e842d170111be544842d05422e6a1e6c00717da31045cb8bb1189e3004087827d21650cde003838906fa0a3c73184b886670964237865318450c661c483831ee60ad42fb8810854b1b0462442598d96000a084c2811745000e1528c55021230fc00185270a561b0c1e684f30632106c2068ba1185e096401e8eb486332f7c6328383070e106c1998ba1180e0cdc12c831915490f3636184dd18c90a960848419187d08be04784e7226108b62e88670836b0a8408380c2828b046c8dd4109828a149c29581b5185e08b427b8423084a31540848ba0845b06d41168f4118a906d60da85e90bde315421784291742312c85e8666836b051463281b518aa176c00185270a5610bc2148ba11896019474390bd062239d462e8c59179213dc40d87850fe6301c3c982a500aa08ba0dac6e30dc2171c7648e92828b149c1c192b4800705145d08003085e3152001c0030da205145d085c5036a13ec1e641b5800631940a28ba1183a06d40038bf703f6301c40682e7084a2f642658c2e879b106c61f422d884630ba0a2cc1d0712149c1c183870a56304c0a2805f00c601940308bc90566301c61f8bdf065a0a7c18a822d18ca13f42718af4828b05146038f27187e0cce00881fb0dc61b8420c840d18aa30bc2f585c70b59051660e814517be0ccc61f87eb0efa1dc42ea433397be307418a8383070e089419683330be6000c11280070dc6315412e86d7084622943f68c2e86672f7c1128007183a149c2958c6509ee1384409825d066505161128c1d18260df41c183cd070e05143c087e10ef21024632832f0bc60c5c36a80110dc61b8440985e909b21a8c3398c630b8a238c2d64779983a304c0a2877d0ee230fc2eac00717ee104c20c840d189631546178f63217a2eec1028c58845b001c54880032359051637186df045a30fc02e8f7b0fc63b3414d8c5d028a3192116c40918ca178c18b8779045a175462e4879807201840db8088826304c471e837703b121d625084cc90db004414a8291012a3a3a432c38506f60c1a061c27d21a502de00880b70185218600880bf1b45215e9608b5316b2140c507485181d24252426c3a90c6e3aca425c8251f91211e07483c51cf120d61e28f9a900315cc2c947bd872e07423d5c7170a251dde1b090208eeb1cec97b4759873e48e23a7c73b24c11d061da864501c23f1a373c007033209fc60644b9871212e2364ce4f0a251aee39c85888cb31cec3a345c1877639aa2d3d1a524b1167e042924e897b332425e8cd68b2703a46d244e781d217c225ec40f19b912e6003829088bf001c1c4837d05211176074847288870ef4392903888431c8416443ed87fe11e21f3c363243d0f961ce8f5c87c70f040c08f2287c31a6489043d78c6e41fa1bac63520fd0bbe2ac83ab205e40d41774341875218dc37a433f87523f72177c637220d0b261e482ba85831cd413bc63720ad09161ba82ee84831c547de41dd87560772110c3c9212107162ab906682870d54048412b86c6072206bc3c9226d034e3e4876080b3206480b404f888612f40e840298d3a1b5a00fc56b09e900661af8ce48023007c014873b1fbe00640088ee1011900c61dd8f70803f013c01483e1003e23ec282850b0a2223d4478886d222622340f788470232424a00fc01f0062007c02c804f00520f8c00c801107ce13d424b8183011101662b5803187fe23d200fc031003e013c364805880630064014804f003e0044303808b00620232068cdc71b020a0c68440598cca0242018c497032e213200fc029009e0f841f1803100b236f40688847020e007c68a40d18062004400c8029009e0164044905f0115007e014804f07c20f8c0188059183e004400f80d111f60f94249884a81a3211c0088019005202241f085050a1623d4478911303de223202cc3e107c6378460f85a70b3e00640088119023636f46a38d1500b202340688d89044238dc6d4829f1156412445040d187c20f8c6de85a700323db413e88ab0ede22743c9839b0cf2)) (q (ReplayFast.packedGroup 6 0x10640fd80550ce201742e885bd18b501762de8c2680ab004437186e108ee30e461b85d11015014620c80070bb23c9c23b8c3917d2132c5e8881b1d323aea024cf2708ed00b60fd8b9d0832108c5c9822d1721007600285f90002000c003838906fa0e1c0248261005a014402a801d085e2e245ce8423172217442658663080a0c1c5c28b9917020a5c1738283151501562178b8e80a310bc5c5401d800e0e1c1be8683061217e41308383085e2e241748419003a2e4c204832d170e0c5454c40498002001c00285f904ba000c22c804907060df41e58051000e0e1c1be830707062a8c54d832f0d720152028c37d0a420764003838700020c1c1c183cb00061b7436f8ab115662a6c51980550722151434186eb0e72205c557882503da3ebc4e59091155900be20c8c3905d2305a00ecb9f171e0e0c1c3802f17150016002801d0dc2000c00080510d8a001c371838906fa018c03285c70b860a4402e8b8d084a302202ec00700e2017403b842517cd01de03b827f084a309203bca8b05d210946144071800e2e3c5c4810f21922e72032c6e10dc6018c032873b1151019600886e10dc608fa031c011240217fa02ecc15084a2e3a028c00706fa0e1c028401d800a0004001800706fa0e1c00e80518d8a0c2200ec0030002001422c80610d8a0df4290852b003a171c01e82431e9a13440db808921c63c4200ec01106fa1b8403180070dc60e2429685210cbe199430186070bfa0a44231805d009216b402881d9003a4ac2031c2e10d8a015401c837d0a4214ac22c8061036e04b4788808902da438c12184cc80ab001c02a8be517e60bac5e5405d918613ec2284055903a0ba41768bcc80a3001c0848be3174e0a0c608402b8bd609448d740058002000c002802b00a201540088bd3000e0e1c1be83072482303c60c8527070614841e581d9035229644fb81cf010a020c5d8897901fa2f1404a833503c901560288005000e00ac12e8527070601540db81e480ab0e0c01c80630a4e022402a84611846303c1c1837d0796001c5f683890a5a1484620833d022a2ec4147846504fa10f45684055981e30641c1837d0796001c5f68387066e132c1848ac300aa09fc03b4051800e2fb460c80050056490412e806305c20b9c0288bd280ab303c0038bed07120df42908bb1051e076c13e8f1113b606745ed405180720df429383830a42079409681b71e22022443081da805700ac0288c228057001c60c837d070e0154976802a80ab001c5f682e905ce31442658bd280a301442068c3280a300140038bed18320df41c1838700aa01441738bd300922f6c79383cb18020cb410d405580ca001c60c837d07060e1c1838039009202345ed8e491e4e30048e1821a80a300ac79380510d72308c290852b18a2133425b8a9e80a3300460c8383070e314c017c32f217100ae607800717da0cdc545827f04fa02c2002cb970b9e00142158c40800b2e5c1c1838700563c9c002832e8057001c1328b9718323d5c0028c0118a60c5c0038265181e0e241c182250cba092c62740059802001c5f6802b183210245ed81a1062a1ae47be8c508003000c12c8005000200bc6198051172e149c1c18c0f067a4a2c08c805f000e2fb40478145011209345d8800b007a300413e8c230bca01740bb402f80020964001800500a22e5c0388bc5005e03f4607402f80020964002800300a22e5c0388bc50b7a313c24183890706303c79382b5018630041158c0f0bc23cbc3be87710ea601540038bed07120df436e8bb1051e00bc049827d216e1acc7c08433015e221456040718a4e14ac18885f30ef613dc0dd831900e1014660780511e4e16e2028cc010d8e1b046288c530ce6178c32e800717da16fc600805100e6097c0fa838907060ad462782a10fc6227c3be84250ee21fbc6118f550c1202c65d880779cc63132000c42f021602c400282590006000403b407180ca3c32000c5bd000e1b1c3608071036a08ac0008bb7180a0a8c5fa40018b7a01c41c48383056a001c2ed85fb0fea00043b8819917c100062ed838906fa001c147806500e216f43fa87f30ee21e4c7908663021208141178f6d1d7a2ed400087e2845f07dc0038bf117e60a84304867311821fba115c06522220d940a24205800e2f745f781bb1eda05145d941b580e20e241c182b5000e2e2c12f8b9f17362e740fb85df0b9219cc2fd889f0fea1fbc3318609173101de058810b000a000c0da86c700e213b423b8077000e00f420c8be917fa17ec3fa87f30ee21e4c7b6867917562f0408d845b1ddd06d619b847683333db45d2410b82163c9c2d8410b8a4e0e0c0f28063049a0e241c18198816300141c4838301622fe42178b8d049a018c0858199864e06ec117410b849a042c12a808e8217018c08c8d96816302c42178b8c816302c42ef84190846302c6048065007a42f4608881b0fea1dc41028ba708b605140de829e8163001c5f1400584b20014607800508523032038c0070b6a16cc5f9402d885e1942002c25900061484295833300e200f40168e632016163c21d8655000a09343ae86c709a100160028bb108522eba002c007054a00140cc842917d90016017827d036a3104600810b05423d9c162800501621e5a0dac1b504550a960038c4f17e2300c2da82a39eda177c72840c38546030c5de42558706) (ReplayFast.packedGroup 6 0x8343028264884f09ac1bc82d90522391402080248823109c6f784111c05109e213841d1bc913562a9805709a91c8e13580af23063c12386c20923591bf61ee83df0f611bde1d5855924d51b9e27387f9013d1b8e0a384e68d9715bc0d481e48d8b060484a81bf01c6039c0384131826214ba359c3ab25891aa616690268cbf03a415b420785da469c1034087822a021a007c00f0cbd18b6007862c845f003c117440b801e102a024c00f009109660078258845b003c116423f801e08fa008c00f00210f3600783cc85cf003c17345df801e21b2273c00f10c102de00780b68437003c10d4205801e0812101c00f040507ee00781fa83eb003c0fa41b5801e06d20d4c00f0351068600781a0833b003c0ce4199801e06620bbc00f02ed043e007810e8217003c0854109801e0422058c00f016102be00780ae8127003c0494089801e022203bc00f00ed01c6007807080cb003c0324063801e018a02ec00f00b9015e007805680a3003c028402d801e00b2012c00f004912de21985de88cb07540eb83770a3607920d6c1cf1a09066e2aa922e8043066c0d68c96801f12dc007802108ca139c2888868896f008425b800e8b1b0ed471044b789ce15dc25b858c801f008400784e711ed11362b792f50cca3c3a007c00f0899008601088a88d470e8c871468b8ade16ac89b46798ade124c35d45ad878a16b2339c20d222d182e336860b0cdd19c639c8fa88cd31cbc40a465f81da03ac01281a92201194e303826300760972328d2d924b1145628a81e48c7f1aa416d83308c5b1544348872d25f218bc31286f70d9a0de42fe8c9f005918a630192128c4f187c8fb462389263bf2304c3ab0df909460f181e10a3609422ffc00d001206522fdc717142117e614985f79d2e119a2f6c13903a1102e390917506a21abc323864b036a1b42117c71b08161a4411745eb88361db22f2c33b246910f60038ea888071c7420142c58ae60b12125c43d0495115e2a38874837306e431141458702051204cc4570131089e316912a83ef07dc11345e38ace3eca102c3a3040917861cb90608bbf15948b74285872a0a12155c3b50555176e1da8e228bb315d495b45d59f7e4afa2e7c35d24f917261a8923c8b8b0d648c7414587120512087c721021d170e34890828b7b0ef439282ba80933cac02484728b77457483d45b9875218fc7eb45b58e7e49822c6c58d108516ce39f92328b6303248ca45ad8dba495a007c35b001d1156349845484ef1cd497e839f0ab209dc8a145ab8ada41da2c1c7390b05168639090ee89fb1ce436b44fb859a4912276c5630e0d07762ac81dc89cf0d8422644e38a6e1c5c7a9402187760082270c2691d7d135e931847790523f22229c7691f4d008639d8fdb1fbe0e64007802083f303a4159402181220d841ce88b510be07b44404017892a049a007c1f908ee0084007877710be143c010847708a6003c0fc8777115d003e00780171f3a023225cc1ab036206cc646419f835606c40cf8c8888a700841bec56f1f59008601090051085008623b80f10e7215bc25c854d1f5211dc00780210b563e842c4816d1c6212ac0ec837d074e114c29744b990d207ac4444477896e114445d88a309a2220439c8477097222a2268c7390d7d12e68e5910b25ea0e6c2a488af1136208c45644b786ca113223bc36506c622a2147c365051d11961b2846488df0d940454465810a4802231c54720591186350841688b310cc7b044518e5e152c885444d8c0e490221fc4f309ea1a7c0b98eda887b1b741d58e46885b1c5c8474417859a1d32205c6ab0d4a018c97c44038c4a100c37c851b0a4a39941bd861488070ddc1c08e650a3e18521e6c17708e50f2e0d2891b070f1db465d41fd857207f40bb433d8026002406a433787764c1219ac3e109d24672199c249235d0cbe1e28f00864f159424683ff08fd0c861e280e903c1035e2ba80d680230f1400843198a760fac22643178e460a0a18ac56b060f1cbc2c342e98006405a173c1e72382042a162c4a9031a13da152c35d03850a8e26890c309990a7e2b787ba802315bc780801103c90a3e04281c88507153482742618dee146c3878e470211096604a803f002109560f3825186ee076a125c54b0ade0eac0ec8f85214a3c040f280950021090e0358e94847f182c2f7802c845f3ed497c837906ee3ab4386864b00c508b60bd8185016d08ae08b8eee8133183404c84388023004470f421b80224c02102c01125a9080e008929083f700448a541f58022455a0dac0110d1506a600891ea8343004419a419d8022499a0ccc01124d905de008914c828b00446cd410f80224302085c011220904260088f3a8187004419040b1802218a2057c0112229024e008911c8113004488f40778022428a038c0111cf5019600890a880c7004484d405d8022189a02bc0111cf901560088f3280a30044807404980221ed2017c0111d9d00b600885ac804b0044012401d9d26168c21c4005807a0fd2001c84b102d000600e80050092000c0008005003a00b434180070b6610bc20c84291e4e2fa40178b93186242f461a865d186e176440d87f50ee2080c13f8c0a805b07ec01684d71836108c33885d1182900b6217802d03f61064214842300aa014402e80630ce2015c23b40638ba2172c612405d988e100c61440558846))) (q (q (ReplayFast.packedGroup 6 0x141444943d982ee079a1b5c2bb10ba141c449836b113216f4445436b85762174283889306d620ec15d81f110b90dae15d850d11221c5c40a42bb85760dac22283d90876220c1fd443b897e143421d44bf90e2141c48543d985760dac22283d921ce22521ecc2bb06d611148358147214a395c0c19093012a0094035927b20520f62222c9130a1a13fc43d888f12410fee477850d10d50f6681783d907b6395c1fd857d1bc90f3605d80cd00490e0e87c8f2d08e605fc83d926f079a3bc21b5c2bb0b860dac490850710f6438447e436b8a22226c43d42bb87060aec1b5443b89fe21ca1b5c36b0a220f9443f436b8a2221aa15dc38305762274870907b120223ac93790f9107d0aee2bd857d0af214dc36c83d907be0f7421d87f5088a185c44f836b0faa1f4c3df8447014241ec8268f6b097e1c8445184ff202e237446282bb074e46423eac36b0af215f42bd889f0a6e111430b87f50876228445288a90afa1f5402180b91079229646588d309fe088446648a19d024384463436b8af215f42bd889f0a6e1b641ec83df07ba229405084470f7e1f0c3e9836b0dd61a0c73488a11153245c27f9017124a21d447048a58af215f42bd889f0a6e1fd483d904d097e228c27f901704422372451d07b1196062447740498792012244fc537088a185c3fa843b0db20f641ef83dd102e207c3e987c3088e028483d904d097e1f5444f48a187b2227e3908c2c8fab41ec7b587d4897f245c47084bf11a51f56826889f0fa912fe1d3903d097d227e27f83c921222374390810f0d0a174462f47d5a0f6232c1d382971e5a07541368153034112fe1ec83df0d0a405c3ea84be913b2274110850b122d227644a8443124a13fc48b43838706141444e47fb838a031c2ab87fa913b1d3c479444587b20f7c1ee84450f86207c1b586ec912b23cc27f88ee87070e0c44a889b9c260ddc848489587061c5c2b1889b221a060c848909308ca0ddc1d783c510ea227403580ef012a076c28e88951e31227638b856309f2225634f87051052206480b88da88cb2254232489b87063fac47743838a22226a119c5730942154c0f181e704aa01dc1c182328feb187c3fa489b8e9e21aa44bc3a71fd911960c19091212611941bf837701ce076494c84e6910315cc42f81e31102095244ac153028e217c8494121892a0482447d10d11f92236886887691131cb403286b12389220e2b980310776395c835825903c92206059807690fb1bf43e5848090eb060c0aa82a48c4312a40c6814d0c4120ee41d888b050622542b183db07ba15cc1dd81e71002037c44186451f921f3c240486f87b60f742b0847a90db122422341859c2641ec1bc8377017e02cc436417b82f60614273486da2e2217c434c1a103c1094642f82508ff749bc0a381db06ee217c0f0825502fe1fec0d0485f81ce217a430d0951036217e07180249097055c709926f20f60de405d9171034200941bb8849a3160782421c3c502ee078241fc0bb0436035a41ec1a11e59207640d83c10aa607840f3818b0a4a139c373880c9037039c8464815911640cc44b47998f322252408c0e3101b015c7a5480b8ace0ecc35081750eda0cec1668e608f330a0c3cc88f88ff7149437347f381ce1fca3ccc3bb073a0a0c76b88b68ed30e741dd82e68e573cb472b906b04b211ca141c8150e5620344088769124a0a0c449472b901a204440587fb095a1da440a89250ada3fdc1de89210f32161c39590590a9223741cd890510462332406c80d102b14043fd4813892643c2406c769101a224c2da880a901b1b6c408880d10161fec3b483db07ba072c29f85690dfa1f2c23d847901be190c32288d7077238947d848118e7a202a406c80b0e7a120c2c5480b8ff61da428088f28ff71fec1be8fe90ed21e623fdc8ef0a8e1faa3fcc1cb014e1dba3fac3d907ba150480385128ed315ac3b4854d20c91dc605084468ed31fd42b583d907be0f743b487f90ee21b6c3fd888b11d6072c24880a7088e1efc2b487d28ff71dc43fc856b0fea1da43fd81cb03d6202c05386db07b20f7c1ee85690e7e1f7c2c587c30906111a405d10d10dd1fee39f903f11223fa4287885c8ee31fe43fd85bd221a1dc23fdc88b120207ac110886a8ff315ac3fa87f90ff61cfc7f3858b109220ec42d818907aa20f405680268ff721147fe89008ff31fe480288448ff31b6c2b587f50ed20f641ef83db07ba1fe4424883b090a0c1c0e5856910b21bf43ef87cb0f8611e422284470c8a185c30f80a1107e396c41e47f98e7a3f9a39bc54b0e6e161a3b4c5310b0e1da439b888b0a8623aa3b4c769112e150c48447718ee222623fac56b0b0517662398f730bb11fce071805703891f6e3ed84808fdf01c401283f1099d1fb634480ae8fd71ce488547e9800214ba3f1c75f1d2a166400483f68fc30fdc22b47b580de3a4a3ccc7990a1e1424485479990e2140443947978be60c423bbc6db07be0f743bb4011874e3a0c05c81d901960042183c54b060d1e4e78c84f50d620c423c2d01d07923cb489a868a8f03395c96c85a68efb1b6c1ef83dd0ace3edc7d747798a9a0e9c741825903b1064e16981928eef3f242b48fb68ee71cfc91845898ade15342c4477183d621fa3b7cf59088d1db61ef83db0d4213923b4c5450a82223a3aec5731fdd1d4e1cc8ec48e9b) (ReplayFast.packedGroup 6 0x2d640f78a6b0fb21dd456a916716920f143978e1302ae41ec1bc917107f51dd6740872f8a162d42352c3630ee90e0e2cb857b16b22c040f78a6b0d4a2b543c48b4907061cbc40543838aae1b7c08780d70aea11cc2ce801b013a0e0c8db46a58af62d640f78a6b0b2e15ec70b8b49074e2c0435287b316ba0f24087857508e618cc89c46a5874e1a92409c39d06c63b2a3c2cfeb0b2d1df6303924f1aa61b52387c5170f5d1a9638a872f21de454c36f83c90aea11cc79691370d4a05e4387809b25111dce3e084468dc33bec80f459780b62d6c02d8a250efa15ec0f585b51505162630386ce8af31b84752443b8c2e457a008c54d00210a0e7e48a8483ef0a0c0fb43b98506165a01fc3a7007d016e3be8589141a15e44098589141a1df450b843b13760ee402d89fb0ade3eb43b9878490271624506877d0af215ec4f78a1707761dcc3c489e08f0b27844118a1c8b1316244098784864b0ee41cd826b064a1fda409c57b03d61df42bc8812902b14f4342925c902715ec53a843309121cfc2b783bb246229243c480a914ae42147d8839914b61a147d08a7a8f0b16242bd81eb14d51de62188468850b0afc13482848cf3095c33745898efa15342bd856f0b6a1e141e2829f065e07940758779040a2b5458e86790e2a162424184931f422d245a880a90f3310cc34290848cf316d42a691670cf22d223c2c77d0b6a15bc2a6857b16021e6438a85890906124c5a484330a821e2456a83a71c2a00fc050878516ba497c3e587c11f42111c1f58b508f3316d43cc8ad5100a2d247af880ba11e2d723fac3a3007d1e662da83a71c2e00fc5a487850f662d723bec79916b21e643be8a0c8fab09ac1d383c5223244f48d580af057207f407680eb0faa45aa3edc17723e51f6638a917f0e5d1f5e929810e8fab148410247998f321f543a78a808fab288c0f5857a8f67497c3e78fc88f3315ec3be81ef0e9e26ea3bec1f10af51dde0f78a848edb41f42fa82350d6d1cbe38b8b5c8d971cec7f84647878a0cbc0f2817902ed00fe2a68f8503b200fc323457b8af62632323c3c10d960254780457b8c8e16d43238337134e1cbc3b6895112fe25bc323856f1f5a267c411857a8edb0eec32383991f991cbe2d986468e1f46fc826809503411bf67ca909c8d5f02c421346478c8e2632355c645090e3f2a323c9a50c8e1d3c4a846818ab20b02323c73b03da3f7c49f460f8e2a0cfa2e8c6070e1a1b5202ec05d0cdd0c2630b830904020a1a2c8c72f0d7d15ee4cb85798a92204a262c133098902ee83581471cae429442180bb034113160368194888b02bc15c443b8e7e1d1a1efc54f016e0fc46b5436f8be60dba10cc21922ed098638d826087bb082481143db8e7648ca15dc5d107e50a0e15d828303de07b41ed8845106e439c8868859109e157c1ee87251e5a43bc0b9844487bb0aec0e583dd07be0a0c29c81ef07b621140f6883721ce216436c910d109e157c3ef8749098a216c3be8841212a037c2bd886e87b70aec14184c50a72072c1ed843b120215e43bb88d48af30f7c1ee8283057642843eb856303da21ac190880110a205cc479876d11c910ee1ed82bb050607b42628539039610ec2bc873121ce3f4443f877710c515e67f5887a88770f6c15d828303da131429c81cd03960f7c1ee86d91fd621fc2b190a10eee1ecc3eb88631042164c19088010f72148c28d817310e61a0c3b6843b10ce386c15144458d3e11121edc2830ac20aec262853903960f7c1ed83dd08e6037c39080dd21de190c35584810e921f7c164836f187913162be828286df39d4204806b06dd0f0e35783c30a4615e478a84c50c96191c031922b005915e616d90c68a7f4524874869306ba018c35886d084c31b7486590e9074a1a4c28e851b0c5e1894130810906fe1a04385864b00c512fe316862f0c4a0d2635886a700590c6e13881a885070a0c47c82830af20c6c14182bb097e241c2a1870f050614fc1a4890e897f0a0c29f890f0b2224741a4c34907760aec2a28283097e24b430788df101623a4356c34b1ded183e14184bf125a0aec0e583991c360f4447487150ef91646141831b05761ab42a292fd12510c6e141853f121e0aec42a831b0a8a0d26819892886370a0c25f892d0db60aec0e583df07ba1e643e987b30dfa1d8441787a50fae1f5443b87d9123a0eec30788cf072602940e881390e76414c46f834911d20ecc3508f35059a1db432186450b2205cc46c826703860ad419c831a8c1f0a0c25f892d0576072c1cd92330e2a183c3be88e88fb30a0c44687d583d60aea3ccc283097e15a4496453f85060aec7f588770a7e07ac42a453f85760a0c7f588770a7e140c387c91d0d5b0a0c25f892d0db60aec0e583db07ba00c440080df11b215a4322887c897f0a0c356891d097e24a479681730aea0f240f380df0e3615941ef83db07ba43bc06e869f0c861f6c27246ad850612fc49486138e360b22201c647080512fe3908283079215d438786f90d3e1ab432184bf123915e67f58876897f0aec2a286d903960f7c1ed83dd0aca1f7c222874902e6458c24044458576151436c81cb07be0f6c1ee87d885770a0c15d879887f749bc05d83cd034221221b5c0830c2601f401241d383a605841198259021601ac3ae41e98ae601dc0f442bb8576222c15d836b221a)) (q (ReplayFast.packedGroup 6 0x2842454d2a9115215cc17381e706ee4b3c2a982330016450a455c487131120ee0f3838110760952454c71505ce1c840f88a1313b6423c4f441dd8446011402081dc847709ac11d46cb8c8a256a33fc67f0d951abe2749109052108f62b08fe4841b11c4106423b847608f41c5424784d60e6c77180530caa091c148423d85b608f435748a58a363ca2451c385026e00ba04fc26d013d228601e8039099d19f6104867c8bbf00bc2ef420d841a097a44cc89909ed227e90b82948ba71b542e986d6913b03842ed48999e8213ca44ac06900be098a449c4ef1dd213e2448c33d237500a62ca8028911f27cc38b89f0911b274c38b89d08ba7174c1a4488b804a165c04f47d984da1f6243fc391071e29ba43ec2cd0276496a43dcb4d0e2e2d3a43bc60706ca4942439cb230e2e2c82438c42f084632f2413c4a1104d10f613583a11da20a448af8667067a084c21e486f8c72089c33385fd005921ae34b86030dad219e2b08433090e11ea431c4a1215520fe93986b1107d21762fe865b22891e4e7b282928bf3060c2b987928b5b09ac2d640cf819e48dc2fc485b9292253c49e813b12f92166308809d087121561048e1883ff07fc2d28f36909f165c14a4193868e064a424c4871329211628e8ee685ef1b3418086d4800f001c17b4841876a4bc225ec19100ee00bc04f4217842e0a4a253c4a709ed104620884bc907f12840da834907de4c5a41dc51f013d165e05c8596906f2d345a39017163120be1c091c1005d202e2b983c503ce07940c681768f0b12842a78ffe8d9700bc1c542e78ae61b2c1d382e7078a09ac0f381e501d601dc065927103a91e064c184fb12f51af61da86aa85cf0b9c3a786ca85cf1b2c3c282e70e2a1af416489928d7b1bfc1eb87d285cf1e1435e82e70d95074e1d385531c2a074c0ec42e7874e15cc49c878113260f2417392cc8f0324e43c080df12e242644c083b11c2e1bfc3784781a13226042b981e703c61e041c0898b0fb201dc85291bf132213ec4bc47d98172027c28f8e1489f70cec27d47858d7a1b2c0f887850e2a1f641648a128fb307c41eb85fa8f0b1af40f889e90d96385c50484210f66284a3c0d10304651bbe3d98a088d7b1b2c2bb82210dee1bbc3c287150f021af484387d393261c5c4c847858d96385c377909301be42441d782210de325c44c986ab13111bbe36586f70de208842bb86ef0e2a1e0435e908701e51e06378872f212608848cf927b028e009404a8e5701e51bbe37b872f212642441c083a70dde1b048cf927b028e009404a819d05291bbe39786f12126060c2b986ef233e071c93d8147004a025470a851d1ce213d237bc72f2126060c27c82c51e3201ac28e8025012a3852377c1830ae61bbc37b472380d6009237bc6f104422acc19c86f110ea42441c0889b1c2e0e9c84c86f70e461af47828f190b96129c34e472396d22aa439182cd0f662bca391c7230f662c12391c5630db61ecc57f84330d0a405c62f8ffb102e12cc3e946f796321ecc57746f18e5e424c0c1857306ca467c0e3927b028e009404a8e150a3a13d47cb84f68d9715dc37883c521221b2c26f46f18de23bac95486f103060d940e38083212649ec0e1909107020ddc077801b012a177c720819d24e605ba378c3db25711bbe1a0833f0d7a415233ec8651fea0c32307c2091c820a4c378914e84eb09cc05d90e704e90b061398731017509d6139855901764bf4160862a825f006c0978274817702ec228827284970f1412544c5898a0aca05dc0bb16b10c5e39683a90c6e0d0494386890e4502ee139857b062e07bc535872b07562d7430790351c2e02ec38a8ad5211e2c02307c27307561cac5ae906b028e41c472b85590dba15ec5a4860f16021dd41e281992286025c33dc38b0cf6421c30486550ded183e8ef87b30c1e2b5221ec43d056d18f694381088c57170c3c045978196009221dc67d026a12aa1c1c63d0c5600b218bc1f1141909ce2cb8feb16b60c5c2cb857b070610ec7f486ef155a16ac39c860706ca1db42ca86d70daa1a5c04980af0cda124c32090bb04e61adc1df903a8edb181c1b285950dae1db436a45f58bea1ada377d2a115a910ee1c185971fd210ea2e8c60706ca490a21dc3170706174439c85ab0af62d742b481070222162c2498b4908662d242a085d104d60e0c36c85970eea4bd41978a6b16a2072c1cb83eb088e1efc3e387c30fa61dac40f81d11f4a12d458e843b0ddd174655683830b2e1ce47ea92f506ca181c36a85d10dae165491f91ac8eeb0f1413583a70e5e145442181770342471c0f3451582f2051c28a43178b2e3fac18b8b5a8ee70b3490843178706165c7f4859707060c5c2bd8623169215042b783c503ce037c21984890ee61c5435f92f514d62d441cb80a707d6111c3e387570ed6044c7d281d100e62c7409c92ba8ee72d242b783c503ce03ac0f281a10ee629ac39c80a725ea343c5a883eb1ede370a3b9c01124de2b548b38b48862f0e0c2bd8b01062e2d742688a6b0a8a15bc39c8fa10b06162c5a88b4909060fac053925f08661dcc3e5460587d6111a18bc3830af615b43938f5f16920c5c53580a707924bd4345915d00162d445a483f523110e0e3c2838282b7056c0e143fb9086148c0a38d8c87070e0c1fd859686d718141b590ae8e5f0e9c94243fb8af6) (ReplayFast.packedGroup 6 0x477c4f8487d935e26c44988789137d207624489428fef279451589ff1382208c51044f3876615a423c8f350e120ff405d869f09e51f660ce84f28f03180c319866e8bdf17bc3af47698746446c0a684e703b51d6e6f3842519b117be12185ee870f06941c345ef8bde3c9c15b47478e8e02a405389ae8e8f24c405689348e831594139470b8eb62822108c60306b608448d645bfa1ee11c48b642078b7e081a37ec13b027a2c9235cc7311f7914d61388024868343a434983a523320d5c8fd8ee10a69042e201834080af206c40e80e30216203402b8379017e139c0d48ff88c17181c1a7866d0cde182c31780890d9e1a24061907c8ca70b3476e4589874a1a4c874834705a618bc31291470112162211dc3c1074e08ea24fc38124950d0619f83410a364a1c24f86890e16192c01645798aea0f248ac847289e31c8487b8da088bf4ba4537442784e21ae218dc0e90b26206c190851b0a4a062c373820486170e141bd830a801f0d3c11a8653001e3e2418d9220847709ac11d85790c6602c405791b0847709ac1e083a71c8a117c05c823b07160acc0768426873b2c3c8198b0a864b0e747658fb101d2164c190851b09e2364486e83251d3518767d8837b0c3303a48f483208b7b3ebc7e48a4e89e3206c40e818b09ce38c408e803903ad0c9603685bd0249091e89e80ae80a70c842c9852701d20f1491987f700a639e4192824700da193479b416d8c5e1894044409982da02642888a08813302640b6873b0e8e200427881ed03e22532278c93b03de26da1e3c4f10d9905b63a0871501320f1c30e86190de21bf4173816d2551186630e86fd0e8202648fe871524c20f1c30c461d8dfa0b9c3a0871501320f1c30e81f1255218ac3e9475395b61c5c56c461d8dfa1d0438a8099078e49840f681f123fa18723a0c57301321bf41738511078a079c3a087530d661d3c3adc93922ce28423a9c57709be47f43068513103e1f0c30f9167213a02b449847418c261d3c4ed471b8e7602441b089468dfb15cc2c980988de317ec509416d8756156472b90a520d63ed40b642378c9a08da35cc3bf1d891aae1f590008d2329bc38b8a708b87290c2898a628b7b197415b42a781be08f204cc0990b7a0a9a216c61f0df90a9e04c85c3085a0a9c4f581ed0e9e294a216c5c30132286c0f6874f14f10a9e2e18099054e0b9c348893b13ba07bc4db8883085a2862348d0990ae607b40f8894d11061da44cd89950e2e40643c042a78132170404c85c30d2215cc50c87171f9220a440c86ab136e08a43b482a68d5702642e1869114321c5c7e488292132280c0e5873b203248cc4fc855113b91a460f680990b861d3c39d8ee114691a2e7dd909c8ca3037c35e45c3813217042e180990e9e14444f8888f13621cec91985a713a918f696189328b8702642e085c28c33183438b86188c3b255c38b89548b87026439d8ee1246600c493080df0a2222342e14619938207bc4a24613926a07bc4d7460d937e07bc4a145c38d7a279451589c10b4f144c30f80ad0df915461da86db251d0a9e50a901713f107de0fb82a68a7f099427484108a6b0dfc8a344bf893219b2247c48f115512ce017888a895f0f24345423d890e08f2181c38f10f9001e1818006893f1c6c31e446187424052220c72d0a7d0ede1db875282eb0ecc0ba4317a3320c5a1e1c71d0785021e02f8086809f1104027417582ea11820fec3c503f90b0e2a382c2887f00cc3ad43b98b86169a1b9c3a9239d0266245809886d3144c4ed434996ae1c5c5aa431f84920a4a137c26d04de10e2168c3b50c8a1c2423c869f20210a5e25f92f884ab01dc0f241b38ae6128411990a701ce045c406416d9f724b640b6413180a2048a04cc131013214440d942338aa615cc11980bf04a906ce21081b2845315cc3108229017e02cc42f807703c508a62b98621115a094403b885f107506ce84c8573141227a45008a1114260ec421985610e2e191438387410d5620a449c80df1032079c0f1851306ee06340c889db09ce074c3ec81d5141607d480b89f68263108484c85732552026494f84d9026207b45388a6714a2221c52e8a6f0866158436d83b50c8a1c5c3838fc7105220ac41680df10321e8c3a481e308f205cc1fe81b30a1a29a425084f3087e1a7c1b4837305a20b3c18f86ed0f62127c11486190c3a0ee2098d0990ae628244f48a011422284c4da83b10e2e3f24355882901be20640f381e30a2643541bb8381031a06444ed861700a20a5204cc6dd0ae6426414b85591cae42941a486f10166220403b81310952026430486b909ed0d2672b83ab0ab222a47dc8fb505ce194214bd0990ae6184c36e829703da29c45338a51086615844208645095e1c547e486ab105a037c3a481e708f20ddc1fe850d14d212842a88eb309e614bc856860d069112be257850d14d112be2b98690852f42642b98613141227a45008a13136a0ec4219857d1f921aac41480df0f8242840f3837707021cb45048535136a3ed450584af09661f9c80080a1015a185c4ed90e9052e05ac7b58d5a8d233ed425085510d361a441bb82a303c9114e1c981cb059a114a456c3a302be0752454c5730dba40bc2ac8e57214a026409888808de322b445480df0e2a25c44c083b10e421bc2456c8a905ce1c5495481f10d66276c50489e9100a))))) (q (q (q (ReplayFast.packedGroup 6 0x9bc297410b8216034c426850f16a5042e06981710215050e1c08385069a0cb2085c0d3075222ac085873502863e7c24f83d084270a4c14a8213070209b40d081e503c2148c07381491145042e06988ab02161cb418b833f0a3a09845818b33169619142bc837116b10986069872d067e146c71488aa8217034c37282611cda042a130ca2921ce2d820fdd09302fa217a09ec1a10a3a146c0f281e306fe039c42f81fb026d034e06991a301a6406409e8ad682871cd40a1413d81a61cb41a08b4b08a6098439680d3074a3ed428c8b53015a0e4c0e5848107661b6c39680d31f7214c428d8693027a07443b087670f0e164c58182690f5a1624557451981a64694536448181a613cc599445384c21cb40698fb90a360e947da84f3115611040a18b330b26114c5b3850116d9114e5ac8b03078719142bc426181a609842e08b60828307d483540d381a63fac56b814101a63fac58f41418e5a034c7f5838d028240ac7da8297045e05b41bb837b0786114c581826914da2d6459981cb0a31114e3b6861885e70e34134851882831cb40698feb028218d424a91d5155d08061a891b88283034c1c6872d1fd62d4c5a582f316660b342408b610b221b6c1d9827914da114c7d2814104ce09a43b28b030f3a0f1410086188903034c7f591ff08e211cc79680e3034201fc9278aae85e73fac0bd8851212a38a484c915b14da2c0c06f855d16b22d841da86450901080630383652046080417986830dad04262aa872d0c6a0b7c344903506ee18ec201810923a200b22c8c0d31fd607748118aae8787034c7f58b6086074b9c06d807123190396072909e82eb0b640a58ff881a7170456b8b1f0b22034c1c68a0f166629b409d830316a60a5c11792ff16b22d845a58175236a1bd2181c72d03960b341c686e316c21b6c1d9850316b2200458182690f5a114c3cd8b4b07860c0a371c4210a062d622c8c8ab0e5a034c39588a9163e0eac5998b610b222d62069cfd301a511a624a84688787155431a927481a72abc1e180d28c1708d4074865f10360c847c4818b04e20094040811d024a010485843c3846a1cb41a7860720fa1b5a069c6e307861cb430584951156426456b8b1f160629b45a58b59071a04ec32283ed01a61bd21f8c0b707e111a61e0881b03c211a409146f594da09e42a181d08dc707741a78607224a01921e1c3c316c11b1655082cd154d1aa62a888288ce3021471745918bca1c547da8ef285471284151447d890611f2234c18b016d10de69b821d08d50fc6233846907e210dc012458986b60c220eec3ab0ab240dc0ee45799e6a1f3c1f643718bf2424a184c2cb06e20e9418486f4889310cc32284488a3319142f144f38e5a162225bc2d3068a206c0c09095078246e40718085029206fa240c4330db6150c0e5849d0f6220a43e5870909ba1202257c085069a1b120b6c35125f205b4916417b8ab20eac0ec8e570dc601e40bd437d84d60df2128c0c510be09440bf84b2889f054c0eb44498db612747db8f3482f70d440bd81c6876f060c0e3439b9cbe0c721bec32110a20f14074817902fe18640288323810a04720a4c14902b2009213ccad7015a29b2008c88d002222ac1be85b50776013484c81730e7e16cc81f80d904f224ec4db8a0313ba28540e58393014a113c50d86db07660edc50c8fbd0b1627e40b5802702820b347d2839b19e61d8438086450f3e1eb44f58f99064509e62da85b301b20df439f903f221e42641dd8747095e0edc13c84491f7a162c01384b71f6233941bd8361111512de3a380d923ba21f41fa84b713da275441189e6896f477c32289df07d6346a224c449127909e636d8747137e250c50389e3143e150c1d988811f620e640b589fd02823e942298cef04f21d9a257c5b50b661d1c227873f207e0edc4a289e50fee28ac3c483991f6227ca227c73f089e009c2c543b78ad61cda1bec37d076e285c2808a14876f0edc02d910f0b66037c280893d13be44b43df87c9096d1126498893510463ef449b43b78e7e16d41db86db066e09cc2b385b31f7a11221dbc337128628ac4df86df089e0ef42b6921b031212bc053804d004e45742bc881d226a2eb41db874108910e6e0a0853d0d5233d419c80a5079e0e6c4ee4449944a278c4df8a1f0a3227f2168c391072e26ca008c88d141222ac49c84f114261b6c008856b08921ccc50885412132280439c8fa11f521afc505851d09220fac4da81cb014e0e5c21985690a761dbc3df87c70f8620943e4876b103e0b4427981d11f4a27a432184b513ee45cc21e4449802215ac2788a130db624e450489db015216444da81cb0a860e4c39c8fa1060e282c2488a1107d6187c22484330ad21f1c842876f0ed612d40e845918a9a164438587151f510a162a68670802313c450986db1272282405d8567050a1ccc50885410ade1ce47d08a0b092212741f5843300221fe44da40119d06004405089e90a763bec92f4285817624e450489db01521144508861f0ade1c2c38a8fa11416461c3df87c70f921e2c14289e9065e037c25b47df88661f7c3e1831891574014446488fa37a144a302c56520f114ee29d8433090a1812446ca0f0e763b844e7488ba28a42ec2fe866687db1594219848507d9221e00186ec84ab15cc12a4883831a04c228cc1cb1f4e127428c48819286) (q (ReplayFast.packedGroup 6 0xc243958b2109561e2458c430995862c8c439837523be2c62109c04f017e084c182cfeb0421084e10980bf009e1cac1f28b21158620142558b18842702fc7f5804f1646423c561421183de29620c9cf530f72290208ad1dd263502fe02780bf03260d8408a4193809e3bdc05f415180d2423208ac95d03e2271a05fc97903e227da027c04f017e0d74087872110d502fe02787fd0a22043c8aa872121de08444e540a381360092027c0a307e2474c0fd804f16ba02fc19a8114817f07ec5ae85cf017e045627f8b56809f110429c81cb03f6425c25b804f022a1c5438b81510326173c8cc887b0692112459a41938e2a1b6c29c81cb0c8a064c8d190e90c2e084c5978ac9165a127405687de842714042bc8b46832713fc1a44115809e11040fd909704261cb408a85cf066a064a08ac35d017e3f24414881909fe2d5408a8aaa8427013c22081fb212e054410985cf032719147e48829105a1d2427f8193168d084e7e4882910320d7425b84ff15560454042859f0c0e2d5427791a30a7d045656990d50f721eac30b8683022a2d1a027c3b50db611040e581fb06ba013c38a871702a22d6c5a88693234646648748b4915aa185c0568433072609a41848318809f07ec22085391f9220a43b187c110320c143968b5b072e43543dc86170d0611641d085cf066a2d241098b51090e10cc027877088b307ec1ae8ad50f562ab45a48115822a0f82182cfc91052206422081fb06ba05445a883050b9e46645a48b5b08661ee425890a0860b2ab40428607060a408a220c4b70166297405981fb14d6110438a81510a0229a2220c0b303f629ac53886451e6a20a440c835d08b21cb453784810b9e0cd422044818a6e02cc522839509c61eac51986ed0d06299c1f08617022911665358151088313fc53443f1a032028c22083f103de264a220c0a308820fc2184c7bf0f8e1eb43c5830888831164220919909b5110622080bb03de1f4c322848109e626242bc89808883110426dc1ef0fa5116622c8505017511661ae81cd05ce11040f7899112d23f24414881921aa1eac271861713121a0c4b087850e8a424484992db1e063d948c285f887e340641f8435586aa38cc7218155209a032c28d849f23b10fc61f8871506ba11644a5869123461a6c5338a6923324b1c52280d925960fac0548d0688b30d748388e4301961f4c43d875308b21e245b14459a0e21d4c72191df10f50fc61f88a71129611641738a6b042a29747d7882d0e921914070832688b3423c52243f190ea41c40fbc50504e5028e05181f7203214444da8fbf0aee08a442b41f7814607dc38a8fbd014607dc28889b5142646942fd41f787e21ae40fb43f183ee14448d289b483ef40640fb89b5142624e43778939059f385c120d08f13b507de80c81f70482410c0f892cc8483141c13941f783e2252a051c1cb0a72028c38a81f70d3609047dc90e90aaa185c04c85111412425c5068a131416466424e86db13b602b4243845883ef1c547de81ed0de1028e2bb80a30d72468c39680990d36215a051c56103da406450986451f9220a44168749014602645048a0d0327121c09ac433214202ae26d847881471b8c0f6901914220e5c29c8a131f9220a440c86eb0d061bb430b80a313b63fcc4e540a3872e14e47e4882910321bac376882d0f221d8c4188645076a1b640e582690f6e19dc30d82690b6e1a0c30b83970a7215dc09a8a0b10ae12ec0c981d1140202ac0518281059e07da09ac4950a9e04d43f289cb07e2217c84446f59f5e2802240c71509011b8e0f781ed203224e2368c0c7038a0124364c039024d18c61d683288c3b3cb423980e3034201fc0bc83c90aea470400bc0b7002d094644b8f8f0e5e051c28f825087bf1254064908108d90b5e07380e322e201c41ef885e858f032431c92d30b6108661e485750431054605f83a105ad04d61638151026a2d0230cc081024d08662398f2d2382038c0a481a1021e0d7410c45f7892a043c39086030c6219ba2e7c0c9074218e4109459184da39fa0dfc4a910bd045607180e702920c342e780b7022a05e40df428385061b2453a43e1892a4a5209ec0b7024502fe1ae83e1233a38ac0428e72816738cc82680bf016604f20fdc1fb02b216422e7c4952102406a2c8c1fb030601fc0e04589a3ba3bba255cf2d02f211cc11085750dbe155c42580d7013a14bc25583e38b3a043a10ac3a106ba0f0416983e3042a45ec04442d786ba1a642e78fe30da21b5c16b920a81970554826911b019602e428d81a103c6481c0df451993463ebc4c2449f9e3e0722240c5551f7111b624a80c90c7217dc2d843298dbe0f2406e90ef08e60ca479643a9824a047424a80da85c7151436c838d015a0ea4289881710421eb43a582e288a70b341d8926308d9088e24a80c7024504be0df814702a62182022c00f069e0f040428e290302408c29381bf008a2184111859b025d0c160e483050dad091616683b1048910de2a787ee883f0eec39d86ad0c3908b61168175016d0ea630f80ad1e12144a0d6c1ad1aa90d0624a9292843b08747c38666867f3c4c21b42338fe608ca196c379026d0ca61578328852b0a54438875a852b107c214842b197d068e66c84191995042e02383f6804300846a881a31915034e069810b0e6248ca137c5ff1e210986004816682e3) (ReplayFast.packedGroup 6 0x100c19480dd21de10e4321869f208a08f429787cb0f9a1bcc3b192630f46074463082eb063912c62bb80ab168d127609580551e5a11cc07181a100fe08840228577015629a2095c0551e5a11cc07181a100fe037c22e8221008a15dc09584ff093a02ac0278ad51f4e208c3b08b5b0f9208f438e9128893b02ac5a4412b80aa3cb423980e3034201fc11080450aee13fc0558a6a80ab0114037850b0256072c282849d096244345b28b2915c2015458583b504d20b8c2e08b7489632d1c5a890930ae2037c35e8afe893b2d5c8868b7687cf3fac5a343d99fd62d5a095c50b008a29cc53f812b0a0a29ea095d0930ae2037c35e8a5480ab0eec26d8593064203a4293817f02f2047402a812a808b01141ec81ef093a142c1f3898a893b0f640f78045085a262c88684458a0a15ea216c1ef039601bc27f857b213244342b889810b8625a44bc89710aa211da208c06f07c70eb4390832885b313fc16c80ba87b30114285894f1fd6173a1b4d0e714f90b6627f905d04e5080687382728243060433881c7237201fc16c8860808b3fac30e81210402013c1f1841100de0eb424a836907b2011455543d9a1320f647e488290ec620647d290170142420455843d989fe2d721b4c1cb009e0da45ab83d908ed0da6027887f039610b41b481cb009e3f2441488190aa2405c59a442d96c62cdc56d86d9202e0ec416684e08823013c5828aff202e20843a58fa5014212548408a9287c70804090804f14d229bc5289017102e18744128fc914e10da61748ad8840304841b4810900de125431a83e31c52206c806820111490f8e31a8495009e1554208842d07c614fc0e58fc910521d8c2a88b3107b23e9424e80a10ef24282216c635092a2acc39691d488232bfc27f8b0107c742441bb91a087b32b4c2a88b2e86d30424090806f06d238a440d8525092a18d480692bd040302dc69b82d90782408c10043698242013c5228a5d14e229447e48645076620a42a88a330a2e0f8406f835789163f1a18dc0852505048626d832101d205fc0bc812080df0d5c03783d90636026405d851125523efc77a431ba5523efc170804f0aee0f8c42b406f85c20f6402785930a3603a419084b101320da41d1831b03b21da486e853500de049432e865b0baa10421b4c2e107b2013c25880990a220d5c22284f30be228244ed8a11015a10b41b445f185c2013c04c8445001e14444d6444581d20c841e285ff226a0ea403090dd088912c617083d9009e2004190849501d211a409290dd05c2013c19080e9024a01840918037078a1116046835b046e12c4185844489c714442828a0c824302dc09043d987b20d74170804f064205e40bf885101d2136c1e281c902b2052427184408bd7051430a43d987b2390c8268e330a360d74170804f078a079c78f81fa87b30b8402785eb0d3245443a283d88bd70d5c170804f078a424405d84ff1316173e0f78a688b87264c0f78a708b6f291c0f7896c873310b43d5435787320b841ab8ecb009d167639090728a7f2b4c27f8ad48a6b019c8f644e384e2001c81144db864205fc0bc885101d20f1403f8085088107ee07580ed03f511168cb82b3088a0924346830c87b30f148c090ed07b10e1e2e18a5e86d30da450442058aae361c10241a5870e06942f58838898b121c50d44b18d2e1a340a280af1069021e04391f889030f148f481e088b317d436a44498dea284a123c3c504d644641d08247108d110629a85f087e30e1426243ed84e239fa1f1c3c50c42422c0bb91f303d10f560fa81d4872716742cc86b6869314dc29c89be86130afc78343058c0e1b5a163c511142d084e24a82c68407144450641fb829207220bdd19909e5013e027817b0406084c7f581fb0a0a2c02101c04f02f6080c109cfeb15dd080e80c897104060e8c709887515fe13fc05d40a38f1e028a101c1ef14a105ee027817b203214444f3417b809e14444f4414f92e207c44f440ab9e5a05e42ba83c9238211cc36f83e50e4a1bec1b190e707aa080c42c855b236d013e0a780ab009e08847f58505163905b6394857521de024424a805da1f6192c39486fb0d86017205fc4950da102ae0a78feb009e053c59180ab017e1c54439821316320c1458e864508660fb42bc87cb162e05ec0b68a59163612748504305817e013c1824213892a18d48ea8a9a815702fc0a7804f04260f7c1288feb16462c6452c85610155084e0a78feb042501e6009800900f2039c1d44213829e013c5918ac3009e02fc1098a590ac60c2458c80ab86922c747e486450866121c414882d21421d2405543498ca2424a184c04f017e0c1458e821314b20e4c36d83b504d2072c2b184950c8a1c1c4148743059613fc54d8b1b05ae0f82182c1832132424c07388930b3e2a6a109c4650ff62c7458c8fc9105213fc40c8b1b0f5640ac5904211892a11b42d882532005053e0a783bb009e1cec77c8e6f145e07b44e3414f809e14444fb405780ae1fcc0a781e12366047a05fc04f017e0c1402783090e2a084c05f923306921c54919887307ae0842184c3090426062402780bf04260c241a4c2110aea0f2436f83198e5e0e9c28a8e2923c620bc0ea838b07c63de2184c213017e013c7f58b230422385c3d98b188427084c05f804f060b3fac4bc4213817e013c18280bf0d4a02fc109804f1586))) (q (q (ReplayFast.packedGroup 6 0x5d62828003050605d4870910d0eed05d6022812b0a0a02ec001889b05060a5c0f78174852f011428280bb052e000a095c0030a0a0114116812a8507141402280030af6443444d85c2845b060c2a784a10ae620fc21a87f0839f055c2a98f17099e1a5497041b59fd629120baca4d14f2459c543414b83ca078429180ed01d601c421b81c10386003423741218242252a055c8430296070a025cbd7039e2ee2022c0451e5a11cc07181a100fe000c0ee818500de15dc02580ab045e0f8a025c61d008b06d40ba804b008a000c0ee818500aa2ce456585a714c106d60da804b02ea011402a822d0b4e3fac564422d9fd62cb20dac04b05ae05d402280030dca061402a8a65070e205c41285bc82eb000c0ee8045009605d40da804f030a08b414183690766072c027829b05c609a4194429b9fd62d22141c1cb15d62dbc2018b10845b29241418a5682eb3fac0da804f009605d47d7882910320b341d9829b0a26000c0c28045045a20b43a482d915790a6e02586d9009e000c0c28045103208b40e58feb15a2498c57e422d8dca08b47f5845e845b3fac5334175836a013c0258045000606140ba8feb03962b6c5a78403160d012e00182e900aa012c7f58b35052e2cc2025c00300aa0ba40258acf20662b22025c04505d208b414d855f00060154025833f015a0e741da8feb166a18b497c869f0c2e1a2c382439d95f240cc579433f965a439c59e429b800601540c2829a80ab214402a429b94c640cc52e422d85d2000c116829b00aa2d148198b3685d3000c28282e907f640cc0ee8ad485d314141748563067e0ecc00183b7039606d41ce855110521c1434f920f0c5a113a1cec4ad03ba0e7458043b78a0a000c0c283e720660774535433f800601bc0278801165640cc58e42e9800614147f58b5d052e2d8a16cc645090e04d62af8134845b08b416b8afb00ab0d4402a42d780060114025c3c50b260c840748851009508b600181b5162a40cc58341b58626011400183c50b260c84074804b85b2136c291851b02fe05e4092811d0606002c07284410c9a192432e865b06ca06d436b404580de000c025850503ba01147f58b30808b08b43fd806f00060114027804b05ae1b6428281dd085a3fac56a82cd076a29ac0e584d6845b000c0ee8505008a0ca20bacfeb14e1012e2a78e29212a206c0c084af0a4a038c1168175067e0094038807f00950b5e3fd8003008a013c17483b71fd6125416b8b6316b60f6459a42d7a122424c1bf82d687f72ba48868ad887cf29bc8868a8287b32b640a98a6e876f01147f58b0485d34bfc00141dd89420dc20a9c1cb05e501162c983211e9e148c0bf8179086d000e02280030442054c0cc81dd076e0f941748b46876f1cac1f28b5485d30f9c4c5415383ba01140018f2d02f20f242ba91c108e6088442f84e702a63d1c2828b5083bb0114001822105d20114001822107ca13fc796817908e6217c0a9807f03920d9455641998ff60cb4255400387b2000c022819903ba1a941db43d9808a07743528b56800701140ee80030d4a262a1dbcaff211e2b4a0ccc1dd008a15c41db819907b21d3c1f3d1670a7d0f66196874f168d0ede001804500de051c2b8874f25c5066600181dd008a0cb40378147033215c413a896d132a26843d58817104a075c28c419993462df4572916716d5051e19683c50dba41ac2ac81990756051c8a182710cf50776001804507b20edc1f381dd09fe09d4022909321220ddc8a0851d01be42648868841009e158c78c869f0e0a20a440c901700de0fec58287b3106d0fee4bb86bd133507760228003076e1acc84982e883af38a40c0835103ba146c0a9927703ad0f9e02280030ae20ba21dbc003008a155c19683e7212642443c7837703b60f3402f806b030644341db84f906ca40a4361929b1b9a32b420e8dc8865b49bc19681790fb60682196c3c5108607940a385150a460cb21ecc003008a0f641f3910d212615c45a7899315b62c1c359880516c50f9e00182e900890f6600180450aae0ba48869093212215c43c7837703b60f3493d836515650ba627f827483bb38a40c083fa80070ba40018feb15a5000e02282e908221fec0ee83d900060f9c3d58feb16a9077602282e900de439c0ee90231555104616c8feb15fd0da67f58ad485d3011416c804f08ca13fc1b48411085a0ba4227cfeb16b510b67f58b5c8823119403790e703ba408c556436985b21194194cfeb16010b662c9832101d2146c292817f02f2139c373844f004904ae10080ba82430ca4538405587820482022c04500aa04ac8ad82d90b6e10440278369039607bc4ca898512ea262c13483b121ce0b8c4d0436980aa0b642db804514e6253c2e7916706d10b6609583c90442015416c44118256486c8ff84108257015409585b7008a10b40f78995015a268c2998849086612744d087ab0c3e3e4224ec12b008a01542db842d03de439c4c5442d94e629fc4a785cf085a423c52a442da3fa459c53e412b80aa10b402a812b093a0eec88682d8893b170c4a58329948a423c528412b80aa15c41e282d880ab0114299805508ba11cc796822101c6068403f812b093a12c4796817922b615dc0558328880709a41d882e28653013c1c781cb1e5a05cc23980df0aea1b7c0378ad315fe2cbc0568269059a0ec41718b550e3a) (ReplayFast.packedGroup 6 0x1d24153898884af000417480f103e20bbc2e18a8713821cd412b42ef83e203c400082ef16c63fac51542ef8afa0bbc00dc6810e6a000c00d42ef800215f40b68a1285d3000417782e905de000402e8a71000201741dd8759147d0bbe00089ab1326439c28889448313000459b898703122992174cb6303122a1a0adc351030202ae0ad80aa85cb03ac8f942e38e5a006a16ccfc9213220a42a88a068553060469d429d909a264202bc23300ad01665068fc9046620a402c8a0a853700042be8039132509de2be816d87ae000a000d0f70002013a05fc3a70b2e3912000c511017e05b42be8001255200e42108a0c800311cc05f816d0afa000c000915b21ea043c7138877257102fe2be8277017e011213bc27709e10a5e4c881f114210a462be85110e16276a13bc3c90aea0b8436f857d00061dd418c426f8afa385c001405d8afa017204cc57d01320b9c00141898afa3974022416d8afa06240b680448313062427842578afa48cc00141898afa0624001423d8c8a497c3e78f348037006c1774213a5462b420ffc1ff0715084613b801b80360ee20dfc3a723821cbc28a867e83273fac27840d585220a4c2eb826d0086116c06a418b81c209a415f870f0551054e1dd8f74826b216429741298d92095208fc36f21dd03e64f489f7251e276a06dc4330c0a1efc3554057a1c60ddc0e280c700ad00e6283803880df3be451e4061892a29bc31a872d23aa28ca02ed06f0089014e77c841e80730144022803900ba397497e8349092a1364128804f08ba014c2c980e9064201bc4eb851b0a4a049409184690bfe06544ff89b313fa0e5494680a113ea04a407c8faf09fe20a43b1881903a210fc0c9405d808a1254028804f01d2048c4fb80c900dd00e6022849500721cec04880610e7615d402e90ee80c300e41708045011a3974028873b01220d2c77c841f1cce27144e189c902a626b201cc2e1008a00e4084872100c202fc3184039808a036c24a804521c60dec1bb81c5018e136402884ff026a39fc0f0811f21ba00e40d441358fe6282a06dc2e1008a125426c8051026a21fc50886d901b60f1407485930642048c234852707e203241d6838b04ce26d40e58a131402112416683b31dbd036e0288135142221fc1a482e10abe27a40c589db01b626d40e58a1314021aa422440db84d21b64028804508d2037c4da81cb14260ed47e4864501b5062e0288045092a032431c85b108da033c76081270246403412b90e510be3d9406f81e51c5a3a8c0c586430862284c0ee8356826b011424a80510c6a1cb48ea89ca81b7163441487430ec6206437686eb05020b92046c0c90c7208447454061892a032431c85b108da19e4093404b8e421e040874045837e1d3c0df8061009e012c109813500890186028805301320c9419080e90d5a17fc89a83a900c23be4046404b8e52024419c81890e3e0f940288207013214448ed84731e5a0374877847104de17fc06f80e302e6190c34f80db0536012c36c823d13ba26dc50181cb08a508f614b81cb047a09a405682e31a060a74687423d93b208f416683b107350a5e14b89ae8097278c50389bf0396012c229429b8a2227ac4f889d5052f08f4746851284a3039c7ad8061024904d6027851100a2094414b84c50396014416c8511090e277417986ad140501160288511008a3be44e940458b82014404c8511008a26ec4f08a2505d20a6a022c0510a22013c02289eb13ba26dc1c682690396191435685e31405011602885110b820ca40228134865326c44f889d505d302b41cc42d9890e0a6a14bc48713d5094624389b6808b19140228fc884270f6c0dfc0510132138a09ac0510132144428289ba80a33fac000c00306fa0002022c829105a1d2409a40018006085c103800307be0154000808500fe06fc97740018002000c0ee8213039a011402841dd90822c1c1d88b3680a3122c0ee92eb0ac2014416c41dd8a0a2d22028c433105a1d2441487c104a2141406f866b023a11e4050840d0fcd01161b89091212615cc0ee82970a3a14a425483770702039c022805124e10b662b084ed0e0a19ac7e486a115e506fe1b881bf2125052600d8148852f060c0e0425190ce15fc11e421380060944109414986b2052423042138006084c10bc10f08e63cb407380e30c6605e40d08051042d084e0018213010a0f742cf85d106ca1d3430383df1e4e0fdc0d2421385b2000c1098a3f146a142c02a8a2d146228dc322857903ba28e2109c6390b620a5c10980c9092a3b0475185dd02ba4b7216cc37d0005032e87f80ca85af02cc1aa42038132080a163d1550b7d08167df820485370264163429788da0d02141c851096d08be0278af0840f0b8402741cf817a16420bac3a10cf905be0c684bc806700cc1034157a102096494a412182ae12840e78f4a808b131c0b740038242000c02283630401011609083c90aea011400181750b760114090822f00de0eb40ba8003052e1e3c14185a0845f04841178002852f11cc090428387921b7c2058eed21e9080608787210c5105d687b8120825706049064121808a1414090910d0401048609580030a0a011405d889b03de15c4090412b82560114247812b0006141402280bb0ae6060c792869f094213d41fe81750ac6424c06f90910ae20ebc382882d0e9211fc322886712e5)) (q (ReplayFast.packedGroup 6 0x11638a80c91fd60624104919d042a03c40ab80bb06b2181c2e88fe1029200bc0128e411c3202f430b865503fa1c3402286d30d0605b20c4c00116c10116000804515ed05b60008faf105220640b6850116f105b63e286e882af0e84848837f0b8a0e0406480f12126039642a917d1c81032607880c880f300045ac800100aa2ccc0698b5f163e29b40ab845d06fa0f1419080e90b26136c5b0807915ae05e408e85230a3602dc5a588230af22d4c32180e50605055e0008b03000205b41ef8b4b00aa2ccc069815707862d820b6c00100aa2ccc0698b1f14da072c56b82f316c2055e39082170c61054e0008a3a8243000455040f9851e055c18d40db8396150c06d40f3807209d4142803904ea088400080c901f20dd456b8557007209d45b09093212215c43c783771606076c84780f3079a0d9493d40f9807209d4142800101f2032401c827515ae2c7c5a5815302422d4a0a9c00116be187c8b2881481f300e413a8559062a03e4444415180022b5c5af8b4b0f122c0a0a7c00115ae47bc5af414780ae04a6000919281933fac3ba80c881ff34fc07f8db88193134406480f986ca0332067c001157103360008aae819700044b240c9807209d4064819d21220e04849878f074e49ec42740c980721bdc13a40c780d613e2046d123005901463658966807302340aa803906ba01448268e431c66146c1e2849f03cd02661b2860700de41f42ca8458811b134402740878a022cba030c56f0c8d013e0008039009e204c58f404f8072204c000804f0072263c0288ad700c2021c1968b4a810f000459990310d061a145a98f170a4616745b0888f0e2a2abc037c365060901860eb803880bb00042808b5280a31dd401c404f800200e45af8775028d00e626880010072013c11782d71605013e7f5805106ba032c8b0804f00ad01668de86ea809f0004721804f16c1015e000898e80a3000458f803989a2000401c86a5160501160008051168500e600086a500720b844c7804516c2015c59986a100b22b5c15f8269113901660008e17047a2d2a02bc0010d4a0b8401c898f008a2d841e08181212a38a41a880df0a361e3c02b8ad7057e09a42ed869f05520cc40a883791de2076a02bce1524f2165a022c0010d4a1b7c0cc915b0aea0f243908b4b21de1e240df8ad68073134400080391626439c581403989a2011401c40518f662cea022c001008a01443528b5e80a300048738b6106ea0f5c027cb4b23be2b5a022c00108861cac5af403989a200044d490e7131d006e0008aa6800709a42ed400180a20004029800100a2000c00d81ed00b10006001801b03da015c77c89c50afa0144022800300ae3be424a8251003607b401c8001009e0e5c29c89cd0062054c071818d00ee02dc09380cd010d015e0008003003607b4103857d00a2011402786d9039627a401c83b5141a4264500805701f211da02bc495019218e48728123019e038c12a40018006006c0f6800114261cec733809080a3000c00d81ed039a4aa439d8ee10c79000e00d81ef0afa014400182e70889013e00d81ed0afa015c02e8039009e0f144008a0d1cd62892027c01b00ae15f402e8045007207b40e58001040e013c030808d25fa28ac4f88a2505b2278a030c01b00ae07b4027838f040e15f402e80450072072c0008a1113d2284c50683b50db642647e48a0110520b343a180f904ce16e202ec1ed039a18340f681cd25520eec1cf8731079e0d8431e40579fd6006c0f7857d00a2000c173857b053a017200dc01b00c2015c03780c700a60262063c0c712621cec77092c2819b185c44340998a220262063c1f10e3502661038537000215f44d882d11382013c04c8045007226ec7e481531052206480b86eb13721a0c2a782a2813326c44988001138215f439d9233211e184a037c05700c214444da405780ae1964288805700c2016403782e5013209d42b9880b0f76033440692f28133018426c84e280df018402b8059078a006c37280990522080c1d3823b04d613fc5058ed92206210c0ca817723cd01662be88010072283202bc74f00de0164030857d008a125402b80390a1a12548718377018e361c5a88aab0c32095202cc1290afa01bc022804f00c2006c01c805913d104a62be806f008a03c4027806100360004509829b16ba08cc84c8b5709f60622037c061029e04a4288806100de15f4120893882530184037857d1c2e144450487b3127101be000899303e2284a030c57d0006006c02886e505ce07da02ec4ff1315006e12b801b01e207c402e80610c1a3fac537406184ae006c02e857700c217041e94061a1ce15f4001801b01e20b9c05d825700ba13fc42685ce80bb03c402e80610e9e0a5a030c05d1fd615f40018e8101e20b9c971405d81e209dc108837520d603c413b81f100ba27a4315855906e608ec17c85ac80bb09dc0f8806100ba2822030c27703e215f4167405d8afa1eca00dc257003601740378a6e80bb095c00d857d00ba4bf4288804521ce24c202ec257003615f44a580610089006e3a7801b0afa264402880450072125487180c7038a2d6c1bb82331b0e04a200dc57d00ba006c02e816d04de144449c426f8afa1dd4001416d80ba05b42bd8375013105b602e804f0afa09bc4c085e502da24e2137c05d12e215f428886451f9224e4416826f212a) (ReplayFast.packedGroup 6 0x1c54178861720e605543cd81890f921e7c1d984170e0248ec13683cd1b0a3a7c2358467086211f2054c0450a3614c40be85530aae0a6c136822104de13c40c480a9017a0e4409f811f078a1eec0f281af0186140c16b82770c2e187c0c680bf045d047e14d80bd0d0a0e44137805701ca047c06181afa1320b2208fc13f059a0cec17881af0f3502a6022811f0e2a05f4110805709e206240aa826f0aae154c14d85210a3602a40a881f503be1884164c50304ed077e28d91bf09e2154c2ab851f03be078c259806d054b45b406641df865a03940c4805704de09b40ef864524be0c0c3a48277105a1c2434f884483eb0e8c8df81e723821e3c41785970716200c0ea40a987461c540aa826d00ae0f143ea87bb03ca079c117817301be03ac2198489225a02a40fa83d5210a1efc77786830f921e7c02092d124760c3c19c83470e061c04165831d0185088602b82a701e505f602b851b02fa030c100ce2907a505f608f871500ae0f4c0be80cd0a9e0cd41898365005e01bc10084c90386060c04c417d80ae0f4c14d851d06e2140413b412983121a84001c18901ca0334070802f045e04a400141558aca15a413b82c90311047e02b815507a605f4101804504420a6c08f80a503ee08ba08fc51b0a6209dc71480c3072e047c0c48faf00b220a43b184bb03a1047e13b87210b3a0f2408f915d07fe3492110c05702aa0f4c2a7814f03ef00bc0664187886621b20bec15500ae0f4c110857103120394066908f005e08ba0aac35700ae03cc0fb803904ee05f40aa8557054a061c2cb814e86af155c2a9805704de13c40c4835704da053c84c83310faa1ecc07243578aa6215a1aace911d250d2e7d0816a84af095c2898250854f00e443a80ba83ef03c482680f283e307dc15380ad03e107de05480a503ed0d261a487e084270ca410980a514cd0d2622b8047260d0cfe19f8d570846357a1a0c0ad12d90cfe20c840d1ab10cf671c8586866302f4022829b09f6030a196c0e5076a0622194c0a7015206d20d6c6db0db206b216cc2d903d6086a193cfbf09bd0c965a380a714d10c6e1c781cb04d202943d687611f490c5e2b9888303c5092618b82488347068c2158429082633320d1c1a3085e106c6fb43198a3a161218bc6a300210c56030832f010607ea182c699260d0c0e281829a85f3046423942ef86b61b52174c2c510bd0b9e957879285cb125c4b4420783d6081c117873b05bb3b8410842078e7240144b48ee112b106d6103856f036a26bc522873f0b0e151c2878a4685b715147d7805910521a0c3b185ed06190b663a7815285af0cec16686851ca908d670b84de82870efc11a818124aa48840a182db01d640ec1b580ae85a3171c2e6866e851718241d5828b1cad0b3e2da8144800300048f842c780021b12069c00101a50046000801084f3000413c42bf8002475a15cc001157d0ac60008b70854f00044cc42a380022cea14ec001167d0a6e0008b52852f0004586429180022dea147c00115cd09de0008b5884df0004507426d80022d2a12bc001158909460008b26849300044de42418002289a11ec001159908ce0008ade845f000456b422780022b8a10dc001139d085e0008ab6842b000454b421180022a3a103c0011495080e0008a6c83ef000453b41f18002254a0f7c001157507b60008ab483af00044a041c580022c220dfc00116e506b60008b7e83330004576417586b6214a0b6c63324a5055e19e90d6828b153471980f2820702bc0a282b881eb0fd47b7803d18e901f604482a8805f3fac017863301ea043c0c4402f805e0d9403e8607112a17447f58157004a040c04a87d70311055e078807d0f1e00be00085d101923fac01780bd00fa03c42b883c502ee0c5c10d90fd001e02ec022887f0312030c07a8a6d0a8a055c1bc82dd1c8a19cc0168ed3015e089a0abc0010ba20c5c0bb860706ca45c45a9868500b21c5433382b110ee00a2081cfeb01ca03c403e85d106ca181c44a80f501be1e3c07786450bbe02541bc83770526424405d81030186052679a882d0e920c9a081c365030243ac12481c682030ddc74440f58db603247f586170c6e18e402280f501ca00043e28a6d1696029c07fc6e124bd03d600086390c2e17440648feb00fa03c42b883c502ee43f405d80b105ba45c45368b4b16a6122406d40e580022c0a061c001166502f60008b1e80fb174400080bd01e23fac84980bb08e6425401780c90312159c1b28607166629b458f83b30d420e3c06187150e5a1c1402288290a8a1d8c40c8059202e1a0c5a986d30726039407f81d10142040c07a80a718fe34bc5a5807d1cfe01c207fc68306ca04e417584d3035a101407f40e58d060e3c1b28111020e03f40e8813905d6134c6a1840519cd030e30383650186041c07e86d50c0e0d942ca919b0d6e17d433686670be6493c12e90bd051a33a42068cea818700047f580c914da181c1b280c3072616548cd86b70bea199c43785f304ba2d2c14680a702023432061c3650da902f61c0826d10d100be163802e808b00045af402f819208241ac80f1008a45b430385d110a63f840a4802f004a390470c80e5017a055c34680c3097d055e96d830d10f20782022c0c9042a055c1d0820906b203c4022869302ea183c22a8fc525b6453c8f2913d03c20e0c86e860110a5)))) (q (q (q (ReplayFast.packedGroup 6 0x3320ebc1530276086a0e7cfc9052d06f6056861f089506be2b78056826b3cb406e90ef08e605ec09a41ad908a3ea200fcfa90a3a21147cb801e835315ac27a90290a3a161a09bc03d07ea151c924405d8a3e017203fc1bd037606a403f856f03ca0f14044878280ff15bc0f2837f0f0601fc08c885f063204da0d4c3630199034674880d082e30e240b8419b85ca08ba0c7c359062902ce05982a682ff3dbc173417d81e20b3a0a2c0f1028903ce07880f282f713ac21d41558b8e042a00ac01504c1054605d8ff704e5053605e80c305361dcc1014143858202ec82b827282831a9c25340ed8ad60cf202cc0f101da016401c8273209a424c2b8858881db0cd41ae80f101da036496391d304da0a6c24883eb0932345a03dc3cb1ee619b2012c08100f60092094c1c909720042081c2fd1eed03a60e0806281b7034c02c403586ee00d2068cd8304620aca063c3c51d220d542f783112391028e06880a319ee09fc69040a384fa0a046ca40718d2e1a34081405380a63e8c06980e908e606b41e281e70a3620040518071048e031c84a84db035e38cc049812507c2120c13b822f040609b430f80db066a0a6a038c071018f3e8c063826e80e320041908fa301d2136c0bc817f00e201e2063cfa310020002051c0e910023e8c09480a30446000400840a390020c847d180a30c1604a42ff9135078a03a423980c7024a0ea424a8e790c8609dc0c480c30af209b2094c0a310020c847d180e902f205fc1ac832309ce01e2063cfa3078a03a40f3851b06422004239860b06b6093404990dd0cbe07e4321826706f609ac0ec80690406072c05e82770312178c06140a39f46033204dc34d02850166372809305a601641d286dd0136109c1a3818f0282386c26f409b87820b4c02c80570dba026c1a183d320d60c04145409b8782016404d90a50145026e36e83a5224e0f0402c809b03ce078428d81a9012e076c051c0c709bd026e95280a280b30e9436e8129068a0f0489390950302026c952805901dd04a6372809282131b940aa40f7813a1c8a06bc8990da902268ee917880fb188c0084065865229cc0528adc80c7067c008404f8dca013c2288092809f11447e980d30e5a013c03285fd02fa00e42e480ba809f013c06984df06a2189431783c1030201f431f806304720332027c72d009e3f4c3338607019a013c39686670bfa180c2a586691cca1a241bd802d0c2a01762928586809f1b9407b8093009e181c7e980cc809f1cb4027805d0cdd013e08486e501ee024c7e9862f0c4a022431b863502f6034c02e872d0b920d4405d86cf009e1a2406b805701b203b411f81471a12343420a8d0a82131b9407b80931fa6034c17184de81ef41b402ec65720fe1b9402e80930926125c39980270e5a152c91280f70d1e0fcc82380d721d2196c0848fa91b1504260d280cb1afa4a6c83e8365002205ac19f885b06521bf4965405d88a20172065c0cb0ea101767e9865720fe1cb4912865b01a6042436a86b500ba02ea084c35109bd03de32b907f0e5a1b94984866905be034c02b80930a36080206bc68f0fd9033e1fb80f707e9032e20684191b81031e1cf905a80af015c39d8ee1019502ae13c826c80d30e54117405b80ae137c193805b0dca02a488d815f1016215a033cf2d00ce11ca02dc4df07461b9405580a903b6446c0af814d02a202e42cb832700b615cc03b81e300d20a9202dc0110606016a055c4df064e1b9411a82052116361c06b826f045e03940c4814b04d2176c181869f04e615cc03b80c703c5024e05580cf0126004497e826e8127033c04985c10199024e0678197039e4bf407891a10212024c1bb9091017604a406140938c6a1cb4303863b03361a2404940ed81e203b20e7c0cf032e1cb480981cf017a1a4c03741cf805e0d943968607244e404c07882e101e609b41018279045e0a6c7d387670f8614ea0dacfeb0089065e0aa8197008906be059837d09b603a42408125023a0e141bd8271092a0b520cbc15501563fac12041558156034c0eb90e701a6015a055c1970156033c069815509bd05f606982e282ab034c0cb82e28297038407240ed865207c411940eb81ce15cc0f1818d09ce20ec08e808100ed039e2b980e72351033e02280ab8e7602ac0488361019d02fe3a781b481570e7c699407189ce047202cc3850559003e1e280a9008a015c00780f3040602fc0a5826d00b205cc0f281e10156148c07580ed06ca01c40e08e4d099d01662448433014e15140e583c5212209dc05e83910db243dc0ad81890186016416683b30d42055418e849b0f421d8c3e081d107d2111a0a5c0bf008a015c00780f3040615140e583c5212209dc05e86d921ee056c0c480c3059a0ecc350814b02e605fc0bc8059243a055418e871509361e8c21b882b01d60fb404b8f35039e079c32183ad0132149c0ff82bc80b3030c87b81890a8a0f148488277017a0e44066802f013208bc38a80a500b23ebc175931c82970f140a541558d420ecc2b2831d0f421e943d187b10fba20ac27284751e6902fe00783c52122017413b400f80ae0f4c05f800f019902fe05f811f800209ba05fc0a91016002c00480bf094220340b0918c817f0f142b981e701be07940b9880b0012003413780bd01860cec1668045072202a402b829b066214f4342813f05ae) (ReplayFast.packedGroup 6 0x4e43568189065a039402d876100ae03d402780450a8a1ef4052822f005e022a04dc6ad00d6218c08f406b8d5a01ac84c885680d70f040c09091013601ac0888037010a0d34097409b8506474c00c406b8d5a01e400c403f839e0a4200cc019017a00fc137829b00d6426428180ba80d7024c1c88019007e01f402b809d05360624061826f0d0a0ecc166813f05e21e6c3c687c900d603940a5864524be0c241368235045d01ae04986e5001d00fe00c809d053600fc0c4405b8c8a08042ae8007104a1e3438482ab0d3e0894154403f819a1b6c02b80f301ea02f4017822f014a3e943b0878d007e024c06186e507660b34007831b01c900fe017822f000e026c83480e48033006426f829b007e15c40f8403f8032137c066835900ae00fc117809d0312039402d908f0e2a181c36a405b8032015c26f809d0d3e000a01fc057003207dc26f401981b6015c04e811107460064137829b03120114054803f0a7a076c0af80a100b6385c10487d5017209b407283030176095403590f280b7036c02b801904de00fc0af804500b6051c4058303017504a61bb9218813b3cb4239812b0192455404986e50aea0f2439090f721de44dc0bd809c819304ac1e480530e4243bc7968d530252032484882190b3e044403c412982560a6c21082c8813b027405481288257064c2fb874f0e5215d436f809900ae034c2ad813482531b7c2ba852e822313443a780cc8217042c3ca8cbc8217109445340fb8e2a16043f440138216130c2cc80fb00263a4a082cde30836330a07fcd8b1f9e1c4a07ec4630d9a0b0c1c9810a81f7166c1f7843881af146c28e80d681ef0a6c1f5826c81eb016410140ef8a82080c070c433037901f603e826e81ab3be410d40d18c8a03840a440c9802217dc27840b188361034653409981e23be404c40a39df2023a04cc0cd1fd60b6402b407580ea09b204bd0ef0cba44ba046c0b1011901f6061833b017901d63d9818880d7185c07f40599df2054a01fc4df0152446a013c007004e03c402c80cd253600fc51981eb13950166066800700fa07ac51980270ade0444083823b0fea153412586bb09262aa439c8fa115622a6c54687991555009e00380cd00b2022401380d1002201d4083811103d603d465e8d7f14d20fac5334059800e03c402c806b064e0d9a035c027012e022406440598a8e009c07880591e3602ea02cc00701a214240084027800e034402c80f700d60d9c013801101e2025628480ba804f0bfc34c854701e20c142509043104e0d240aa82fb1f1a035455487390cce0ca4013406b800e034404c4059812e001c068801100ea022407e8c81014603dc078856f00b24a6c11580d9078a079414285fe80b303dc2b78089012e001c068801100ea028c07e8c81012a03c407d9051226e47740778ca306ee0e04769806b0d5e32c4657840f196a196c330889f196e3efc02c40fb8ade0f140f28259025103de06880f10931034631180cc819304340888cb2814704340838c6e812f03343118007012e033419c80a30d320324274830d02aa13f2064c01109a6058c0f58a328147001c04cc0110a1e2aaa04bc9cb15460cec54d408981e2001c047405985420162043c10501f610940438f3d19d1021e082842508363452041cc71081a31ca03dccdd0832335a02ccaab07d62a5201cc407043e347a01bc03904e900a6731807a803303240798e4300b1001e0308037000e03c4014910f00320222014c107010e00dc2b7817d000e03c4014872707921be42c5915d004e05b40874029810e181c0438083006e15bc2c183071faa001c1b287390b2a4bd436a829923360e4c8d68667005242ec144828d1c81021e0038a93006e05f4519856f0b062aa4053830701e2020c1398061000e038404381570ef60ffc0448cea810f3bf401b4083806e01840c18739003d01c61b2807e80c3018401b80f11fd20d9439c87eb25ea14740fa81de80c300dc0038739038e1df401b8ce50e724bd40fc8aaa8077151c2508fef01ee14ba01bcfeb000e03c40fb81468057062435080c2800f00ac1e280f11fd6013c00381e103ca148c007835d254e00da003c18102f2013c7f5802b01e2003c1ae8037000e09ac0178480800f03c40158feb02f2013c007835d006e06d42b880bb0072080c1cb8181018643dc0c48107078a033402c8607046e0a6403887150e8a0b6c0d083ed012e0acc0038333039100de0bb81fb01060332015c571020e04341e280f10ade3f54030802b0b56079413587330b66034413987390ba2162c97a808700761a840ff80370656394c326865b053100ee2808b56806f028c01b804319aa1034663402b8c4605f407880d90ade0f140f280610ae20a7c7ea8107021a0c1c139812b0d3e056401d81b703761ce404c858b0daa2194013802b0569056626e8e9518e504ae0be80f101b215bc1e281e500c21364083810d01461ce404c858b02b2063c1ae802702520cac01d88650569028e63d803d0ef634742068d22813316ac0be856f078a079414f84d91faa3fa42288739075a3a5404c80a30b5204ac77f40a38e72041c0be858b004e08747f492f508a213647ea81ff014616643018298814703c406c8641151a0ffc05142059f4a39642f041ff83be0d8c0fcc73901e2442c28e81f586e207c628080ba83bf0d8c55541d98062)) (q (ReplayFast.packedGroup 6 0x53c03a81710eba031c072400f809e017c390804501e2005c139802b01e2003a022c017018602f402780450e42016a02fc0f100be005c0498063018602f4278805a80c703c4193801880bf03c400c860706ca1b54314810f00de1a6434f804f001f003c001405b8626018c07a874f00fa03c400c86d9009e017c1c882cd001e062407281dd00b63b7413981d3045e12340c5406383d6017e06a826e800f0a6c2b7858300be2d5c2b4829b00c6262c0a28a6908a22d542a2848d000e3f545978b47064a10cc3f5851d06e22d441ff80d115fe0cbc06f847b0f961f443e08757030e1094089405f8536018c4c58145084240b45a88549064a017a031d0050535017e14d856d01e213642d583c9000e03fc8ae83ff1a1101669028e9280ab262402a86ad1305015602f899d076601644bd805500220cec16689890e9e253409d8057066e266c36c8545072e072c2b78fad132a178410282d70f361eb41ed827b12d5017e02a80111312015c2b78fad08422654281815080b3015c7e1898880ab015c7f489888093010c093403f8a12143c2bd856b207e1e9c4a7402f81fa4c3200ac49700aa012401f8495002a120c0178033845e03d40e587c500d21b6413680ab031210cc30f80ef0ad2014c8428f610f8e039433a876b0f1609a40e88287096a00ca017c49700aa03d40e58495007e1f1400a804900d21b6401784830dfe02740299155084212b4117826d0156030c38c80e504ee10cc30f80ef106609a42b2810f210a3d843df88071f5616bc33a868680ab012401f8497092a0054241822f04da150430f8055053603dc80087c3103e205405e81cd0166092411482c880ab01540248497092a09b4219848300a6005c0d9832d00b6017c13b4055892e02742398067022e2042024c049092e1ab477c801a80930154024803f092e125424180590e9e03d202cc3b10626016477c81ec80b310cc2a281cb04d20e5436c81bd0f7e406477c82c70f59015624b80531df20852024c495002a3fac0088207017d00fe24b803e805f125c017803f802e024a017c03f002a03c40cd8497007e014c0178495090609b407284330a82187c2898817103e20943e18fc901de112c0c480a11e960584024403f80a6015401f8497002a120c02c82b908660ec403181991f9215a4322882d1f8e1d2406f847900620ffc1474063892e005402c872905b9016624b8055007e120c18980930a26207c3e185410e9e038402c4055807e125c00a84830e9e01643568543012608f42198f92807f1d3c029849700b2072c24a80d305621b6400a8233038a00fc0df8729077a476c15185750ffa025c0f282510d3e02440b9833908a500fe0e5803f002e0a8a01fcfc91052206406982b10466154412b835303d900be24b8495002a120c04e803f00d6024c031802f037e08cc3a780590396014c0e28fc9105220642a8901904ad00be0298483002a125424b806b0126018c01f809d0e9e01642198055076601b415c802f00f5015602a81990c3e2212036c4330a823f2432288291f8e1f0406f81bd006201b203dc0ad0c4d01ae356803e80c7018c11e403f80a600fa031c29d054614f41f58062807f125c00a80f1013a065c24a848304da066c035851307d600fa035c5410c3e01aa036c2270a020a3a01fce4f007d01ae034900880c7144c30f87fe80bf06242b483ff00563f0200ac495092e00540f6843300a60854241805f0e2a1c840f783b50c8a15a47e48fc7105a037c3a4847907fe076410b405f892e005491980cc806b09ac330812910b9005600a865d1dc2005432d8495006a0214811859f09d23c9c0d24035802a196c01a864f22aa043c17c820c806b005432d8657092a125c01a805f02ea01ac0088017018601f4031406b802a196c32b803500be3c9c24a808b002a195c14990f3022e030405a81e880bf046c18f4035802a195c32d865d00d600d408c811b01020a4c080825300be184404f81e8806b01ac00a865b092a097c274865b01ce3a1c0d24015806a3be400a80850236020408c806b0ae6079c0f1810102de06747a4406b892a004424b8000802b43d401a80150c0e0692031c05300d9005630380150e2a00d424a84e900d6408c1a7806280db062405e80e50ca609da031c4950cce163c0088f8b02fe067c2ff857309421f6200ac60702ea3be401a8495092e026c00881a509d201ac12f834f014a00543318f8b00f6018c0d38d66802b0a4c8798117080a39e42cc8e85002a01b40cf40a582fe0314881816d07ed026e3039023011713a40d2406b8e9a13a4202877f04c9018e029805b831219140724035806a016c793860722da097c105866706da0474121879705d100d602d811902360fe42d1877b08023c9c02f82530ae600d40f3405f8ba6097202dc66300b6046408d877b02023dc202dc6651e4e125c24a825f227e098c274836100b6045c12187970d8e082c38a924f069e0044049805f074e4a5c7c781d50372211202fc33900be3c44269814c80b704747938665227e098c12f820b06c212542748497018a02d402d924f0d821b1c008807700bf21140cf816b0206133202dcf831d2a01e400a806280ab0a441f581be805f07141f58296802f4554017400d801a020400b402f80d6218c04d818106a2056c84a8e29038e01540e185230a36228402f8057006e) (ReplayFast.packedGroup 5 0x1f8c024801300ee002c0048e93003a16641f984c100e9004e009880e805709cc0158142805301140148f6e8043000c7a080208117022c2068104804b00946e084251955024e0d58d65085e324a045c105084a3342042c4cb039101fe1af807e805b00b405785ea803f00340194001803e000201fc03f000100be0178000810306a4000407d835a000203dc137000100ee01d800080bb0174000407981da000203bc0cf000101d61a4800080df0d2c000406d8f4e0002035c307000101a6226800080cf1afc000404d809a0002031d10f0001017e97a800080b73ea400040579f420002029cfd50001012e3c18000809315ac00040458a8e0002020c56f000100f624980008067162c00040318b0e0002015c54b000100a62a48000804b10bc2118ca6803717a47938311056d006639e8000802f02b44a5400f8002149c29085870a5a14ac07d400d8e720002001c003016236f2001c0b1084a32a2000c01b1df20064137801b00063be400040038006015c00d8017001e0204012800d0ae6038c42f807723990036001805701ce15cc006801b1df2005400b8093062e048c0f180eb031a02dc136848500650096001805700360204073801502123e5c3aa8e93058a16642d1802910be04f4320400f8c0e005402981a309de003c13140198036000c02b801501f1003600d800300ae005400b8053019211c41e4847301c6003484880852102061441e8041041e096c1af8078801b000c02b847301c63cb403383c9003600540158031031a09540128019001a1764085848504d900c6015800300ae11cc0718f2d00ce0f2406486df0036005400b8109032a04cc252812d00961c8408790f5055e475416885cb232e0e2c26a83ac80573be400dc0450842000c02b8053042a005c15f80cd008a00c406f83bb212200f40158093022203d42a2839703961b6400d8121058e08440f781d7043609a4322833b1f561ebc122876104fa1ef2022c02b019a005c02480450d3e016c39d8feb0122035419c801b058e085c76e81ee80b71ca487740498006015c0298214808b03348208045007a00ac0018057022203d40e5801700a605cc796801b042a048410b821105e607ba022c03d0056044407a81cb0006015c00b80930db2014c00d82150242114c108403d87b60332015d019019900a600a885f0261006601e8048801f181c00a8125024e003c01491d4801f049436082c5052a217c040804880070264066805f0e42181c02780f1003202a4007835b0d320594031815d23023ffc00b8ea11c3a0c2c251869f233607f4001400f80be1c8402780f101521c5400c8045001e15cc250822d0306))) (q (q (ReplayFast.packedGroup 4 0x143c032401d822a01ec06380cb020e00e200dcc77170210642118c73001231c200bc0490cb6006c30185fd24d200b2005c5a50f6a0502003c6610049000600f80150002001c330802b003e001c01e800b00d21c42005c0070c0e00d400b800b003a022400385010002007c97d8015006e00f41ff8d0900d20c9200ec035002e002c00f80070cca005400e4017802e000400f800725f6199400a80030106041c01740358002007c00392fb002a00dc01e815700063fac0308960802f007c01e8015000200dc02180d9000e198497d80730006196c0458665021a005c7f589930c8a181c4b8843d00a600d2021c01f000e000497d80730006199400a8087005f3fac00ec1af00ae14044c540178cb6199406e400b80fe3bda003c001001a001c00586d50dae3f3c04281a48017001c000804f001a0d7400581a51f9e1d7c36685a50b32017c34e400b86a2001c000801f002a013c139800d006e00f43f18017001600bc1fa400b89d20d941ae8043008e0ffc02c842f193a002c639801d19a501666af8d931a3e380400ec2ed153a25740538a2e802f017c15d400780e23bdc006804f00be000400f801504e614040034013802a084c02a8017033500060c1800d0002071c006835d009201b402b808100fa070435880588017324420c8c8e8013) (ReplayFast.packedGroup 3 0x10401e8001002a012c40480230f2e04548ee803b09ee05a4074401780823dcc96f8e868007010400c803d0cca00c402e80450e22007400f80790bce198400a865b0082180c30380170005007e7a08f3d0095000e000808f24d2000c046929a803b00f400c80010022005404a4019807a005400e8055077600643d483db01b20104000801100620114037885b014631a42878341007d00761dd801907a20dec3d4803d002a0f6c06c8063009a02440008011003a196c7a0824f20c604543c791dd02ce07cc0108107010500761dd801907a20dec3d4803d002a0f6c031800101b2010400880310a3a0114037801d0036)) (q (ReplayFast.packedGroup 2 0x401e8011002a003402b80070012224400280390196041c287898a801300640018007001a010402b805b007a0694014817f0026006a003c00d0082015c02d8001002a13c4007806b007a00440058017003a00241e386670322102493f8e9301ae0bbc17b90bb05ea023c0038027012638d4028401d801e) (ReplayFast.packedGroup 1 0x68033000200f400881b10006003403340038032000401e8011002a025400180190082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26099 : (runProg 6 (evenMask 217) (s26099,get4 s26099 0) p26099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h32 h36 h39 h44 h79 h80 h88 h103 h108 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s26099 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,(R Z4991 u32 32),Z883,Z883⟩,⟨(R (R Z1812 u100 100) u103 103),Z6428,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u124 Z2663 124),Z7784,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z179,(R Z4126 u20 20),Z179,Z179⟩,⟨Z1111,Z5178,Z1111,Z1111⟩,⟨(R u39 Z2003 39),Z6737,(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2942⟩,⟨⟨Z363,(R Z4551 u32 32),Z363,Z363⟩,⟨Z1349,(R Z5536 u32 32),Z1349,Z1349⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6966,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3216⟩,⟨⟨(R u79 Z544 79),(R Z4838 u32 32),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u93 Z1490 93),Z5956,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2475,(R Z7503 u88 88),Z2475,Z2475⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,Z5041,Z933,Z933⟩,⟨(R u36 Z1830 36),Z6540,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R Z2755 u56 56)⟩,⟨⟨Z247,(R Z4260 u20 20),Z247,Z247⟩,⟨Z1155,(R Z5347 u20 20),Z1155,Z1155⟩,⟨(R u109 Z2110 109),Z6805,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3018⟩,⟨⟨(R Z402 u88 88),Z4687,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1385,(R Z5606 u32 32),Z1385,Z1385⟩,⟨(R u109 Z2316 109),Z7004,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨Z573,Z4887,Z573,Z573⟩,⟨(R u93 Z1531 93),Z6028,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z7543,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4003,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z985,Z5089,Z985,Z985⟩,⟨Z1941,Z6608,Z1941,Z1941⟩,Z2785⟩,⟨⟨Z285,Z4315,Z285,Z285⟩,⟨(R (R Z1222 u20 20) u32 32),Z5429,(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2170,Z6843,Z2170,Z2170⟩,(R u124 Z3085 124)⟩,⟨⟨Z478,Z4746,Z478,Z478⟩,⟨(R (R (R Z1439 u20 20) u32 32) u60 60),Z5693,(R (R (R Z1439 u20 20) u32 32) u60 60),(R (R (R Z1439 u20 20) u32 32) u60 60)⟩,⟨(R u45 Z2337 45),(R Z7117 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3317⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4920,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6136,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2532 49),(R Z7646 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4064,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1039,Z5132,Z1039,Z1039⟩,⟨Z1969,Z6707,Z1969,Z1969⟩,(R u120 Z2878 120)⟩,⟨⟨(R u39 Z310 39),Z4467,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1307,Z5488,Z1307,Z1307⟩,⟨(R u44 Z2199 44),Z6880,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z503,(R (R Z4788 u20 20) u32 32),Z503,Z503⟩,⟨(R u124 Z1457 124),(R Z5746 u32 32),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7264,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3451⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4960,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6352,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),Z7735,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,(R Z5003 u32 32),Z920,Z920⟩,⟨(R Z1817 u103 103),(R Z6456 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2682 49),Z7795,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4146 u32 32),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1128,(R Z5313 u20 20),Z1128,Z1128⟩,⟨(R u39 Z2034 39),Z6748,(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 Z2973 124)⟩,⟨⟨(R u16 Z368 16),Z4615,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1355,Z5554,Z1355,Z1355⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6973 u88 88),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3237⟩,⟨⟨Z548,(R Z4850 u32 32),Z548,Z548⟩,⟨(R u93 Z1497 93),Z5976,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2485 u80 80),Z7522,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,Z5050,Z954,Z954⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6560,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,(R u120 Z2764 120)⟩,⟨⟨Z263,(R (R Z4270 u20 20) u32 32),Z263,Z263⟩,⟨Z1172,(R (R Z5364 u20 20) u32 32),Z1172,Z1172⟩,⟨(R u109 Z2122 109),(R Z6820 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3029 124)⟩,⟨⟨Z406,Z4703,Z406,Z406⟩,⟨Z1402,Z5632,Z1402,Z1402⟩,⟨(R u109 Z2322 109),Z7022,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u120 Z3299 120)⟩,⟨⟨(R u16 Z577 16),Z4896,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1535 93),Z6064,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),Z7588,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4015,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1018,Z5096,Z1018,Z1018⟩,⟨Z1947,Z6624,Z1947,Z1947⟩,(R u120 Z2817 120)⟩,⟨⟨Z289,(R Z4328 u32 32),Z289,Z289⟩,⟨(R (R (R Z1227 u20 20) u32 32) u56 56),(R Z5443 u32 32),(R (R (R Z1227 u20 20) u32 32) u56 56),(R (R (R Z1227 u20 20) u32 32) u56 56)⟩,⟨Z2181,Z6847,Z2181,Z2181⟩,(R u124 Z3093 124)⟩,⟨⟨Z488,Z4755,Z488,Z488⟩,⟨Z1445,(R Z5719 u32 32),Z1445,Z1445⟩,⟨(R u109 Z2357 109),Z7136,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3335⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4940 u20 20),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6168,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2552 113),(R Z7659 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4078 u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),(R Z5141 u32 32),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1974,Z6714,Z1974,Z1974⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R u79 Z334 79),Z4495,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1322,Z5497,Z1322,Z1322⟩,⟨Z2230,Z6891,Z2230,Z2230⟩,Z3179⟩,⟨⟨Z507,(R Z4802 u32 32),Z507,Z507⟩,⟨(R u29 Z1469 29),Z5800,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7291,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3456⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4968 u32 32),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1712,Z6368,Z1712,Z1712⟩,⟨(R u113 Z2604 113),Z7743,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,(R Z5010 u32 32),Z924,Z924⟩,⟨(R u36 Z1822 36),(R Z6476 u88 88),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2719 113),Z7847,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z193 u100 100),Z4163,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1143 u88 88),(R Z5328 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u36 Z2043 36),Z6758,(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u16 Z373 16),Z4656,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1359,Z5576,Z1359,Z1359⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6986,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3261⟩,⟨⟨(R u79 Z556 79),(R Z4857 u32 32),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1507 29),Z5992,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2492 49),Z7531,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z960 u20 20),(R Z5076 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1871,Z6572,Z1871,Z1871⟩,(R u120 Z2772 120)⟩,⟨⟨Z270,(R Z4288 u20 20),Z270,Z270⟩,⟨Z1193,(R (R Z5371 u20 20) u32 32),Z1193,Z1193⟩,⟨(R u44 Z2139 44),Z6830,(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u124 Z3033 124)⟩,⟨⟨(R u65 Z441 65),Z4733,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,(R Z5657 u32 32),Z1409,Z1409⟩,⟨Z2329,Z7067,Z2329,Z2329⟩,(R u124 Z3303 124)⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4907,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u29 Z1564 29),Z6080,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2523 49),Z7599,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4028,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,(R Z5104 u32 32),Z1025,Z1025⟩,⟨Z1951,Z6664,Z1951,Z1951⟩,(R Z2839 u103 103)⟩,⟨⟨Z293,Z4352,Z293,Z293⟩,⟨(R u29 Z1267 29),(R Z5455 u32 32),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2185 u108 108),Z6852,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z495,Z4762,Z495,Z495⟩,⟨(R u124 Z1449 124),(R Z5732 u32 32),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2361 109),(R Z7176 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3372⟩,⟨⟨Z696,(R Z4950 u20 20),Z696,Z696⟩,⟨(R (R Z1656 u80 80) u88 88),Z6200,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),Z7689,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4095,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1082 93),(R Z5147 u32 32),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1984 39),Z6721,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2893⟩,⟨⟨Z353,(R Z4528 u32 32),Z353,Z353⟩,⟨Z1330,Z5516,Z1330,Z1330⟩,⟨Z2235,Z6911,Z2235,Z2235⟩,Z3195⟩,⟨⟨Z511,(R Z4815 u32 32),Z511,Z511⟩,⟨(R u29 Z1477 29),Z5809,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2420 109),Z7361,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3489⟩,⟨⟨(R u16 Z795 16),Z4977,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1756,Z6388,Z1756,Z1756⟩,⟨(R u113 Z2614 113),Z7762,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z929,Z5027,Z929,Z929⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6512,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,Z2742⟩,⟨⟨(R u65 Z227 65),Z4187,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1147 u88 88),(R Z5340 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6778,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,(R u124 Z2988 124)⟩,⟨⟨Z386,Z4672,Z386,Z386⟩,⟨Z1380,(R Z5599 u32 32),Z1380,Z1380⟩,⟨(R u45 Z2312 45),Z6995,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R (R Z3289 u32 32) u56 56) u60 60)⟩,⟨⟨Z568,Z4871,Z568,Z568⟩,⟨(R u93 Z1527 93),Z6012,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z7536,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3976,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,(R Z5082 u20 20),Z971,Z971⟩,⟨(R Z1920 u103 103),Z6592,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u120 Z2776 120)⟩,⟨⟨Z281,(R Z4296 u20 20),Z281,Z281⟩,⟨(R Z1198 u88 88),(R Z5410 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u44 Z2151 44),Z6838,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u124 Z3079 124)⟩,⟨⟨Z459,(R Z4740 u32 32),Z459,Z459⟩,⟨Z1413,Z5674,Z1413,Z1413⟩,⟨(R u45 Z2333 45),Z7089,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z594,Z4914,Z594,Z594⟩,⟨(R u93 Z1581 93),Z6099,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),(R Z7635 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1035,(R Z5116 u32 32),Z1035,Z1035⟩,⟨Z1962,Z6688,Z1962,Z1962⟩,(R u120 Z2871 120)⟩,⟨⟨Z297,Z4403,Z297,Z297⟩,⟨(R u93 Z1292 93),(R Z5462 u32 32),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,Z6857,Z2189,Z2189⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z499,(R Z4784 u20 20),Z499,Z499⟩,⟨Z1453,(R Z5738 u32 32),Z1453,Z1453⟩,⟨(R u109 Z2365 109),Z7251,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3412⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4954,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6232,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),Z7704,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3719⟩⟩,⟨⟨⟨Z172,Z4104,Z172,Z172⟩,⟨Z1099,Z5164,Z1099,Z1099⟩,⟨(R u39 Z1998 39),Z6726,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u113 Z2921 113)⟩,⟨⟨Z357,(R Z4535 u32 32),Z357,Z357⟩,⟨Z1343,Z5530,Z1343,Z1343⟩,⟨(R Z2239 u108 108),Z6953,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3207⟩,⟨⟨(R u79 Z539 79),(R Z4827 u32 32),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u93 Z1485 93),Z5845,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z7376,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4982,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1762 u100 100),(R Z6404 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2628,Z7773,Z2628,Z2628⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z905 u20 20),Z4993,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6436,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7786,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z181,Z4135,Z181,Z181⟩,⟨Z1114,Z5181,Z1114,Z1114⟩,⟨Z2030,Z6738,Z2030,Z2030⟩,Z2946⟩,⟨⟨(R u16 Z364 16),(R Z4552 u32 32),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1350,(R Z5537 u32 32),Z1350,Z1350⟩,⟨(R u44 Z2246 44),Z6970,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3220⟩,⟨⟨(R u79 Z545 79),Z4840,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u93 Z1492 93),Z5960,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2482 u108 108),(R Z7504 u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,Z5042,Z934,Z934⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6548,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,(R Z2757 u56 56)⟩,⟨⟨Z255,(R Z4262 u20 20),Z255,Z255⟩,⟨Z1158,(R (R Z5352 u20 20) u32 32),Z1158,Z1158⟩,⟨(R u109 Z2115 109),Z6807,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4688,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1386,(R Z5607 u32 32),Z1386,Z1386⟩,⟨(R u109 Z2318 109),Z7007,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u44 Z574 44),Z4888,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1532 93),Z6048,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),Z7544,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4006 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z986,Z5090,Z986,Z986⟩,⟨Z1943,Z6612,Z1943,Z1943⟩,Z2787⟩,⟨⟨Z286,Z4318,Z286,Z286⟩,⟨(R (R (R Z1223 u20 20) u32 32) u56 56),(R Z5432 u32 32),(R (R (R Z1223 u20 20) u32 32) u56 56),(R (R (R Z1223 u20 20) u32 32) u56 56)⟩,⟨Z2171,Z6844,Z2171,Z2171⟩,(R u124 Z3087 124)⟩,⟨⟨Z481,Z4749,Z481,Z481⟩,⟨Z1440,Z5701,Z1440,Z1440⟩,⟨(R u45 Z2338 45),Z7120,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3323⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4937 u20 20),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1592 93),Z6140,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2549 113),(R Z7651 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4067,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1040 u88 88),Z5136,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1971,Z6708,Z1971,Z1971⟩,(R u120 Z2880 120)⟩,⟨⟨(R u79 Z328 79),(R Z4470 u32 32),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1315,Z5489,Z1315,Z1315⟩,⟨Z2209,Z6882,Z2209,Z2209⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z504,(R Z4793 u20 20),Z504,Z504⟩,⟨(R u124 Z1458 124),(R Z5752 u32 32),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2385 45),Z7271,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3452⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4964,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6356 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),Z7737,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z921,(R Z5005 u32 32),Z921,Z921⟩,⟨(R u36 Z1819 36),(R Z6460 u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2708 113),Z7811,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4147 u32 32),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1131,(R Z5314 u20 20),Z1131,Z1131⟩,⟨(R u39 (R u36 Z2035 36) 39),(R Z6752 u88 88),(R u39 (R u36 Z2035 36) 39),(R u39 (R u36 Z2035 36) 39)⟩,(R u124 Z2975 124)⟩,⟨⟨Z369,Z4651,Z369,Z369⟩,⟨Z1356,Z5566,Z1356,Z1356⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6974 u88 88),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3258⟩,⟨⟨(R u79 Z550 79),(R Z4852 u32 32),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5980,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7523,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z957 u20 20),Z5056,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6564,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,Z2769⟩,⟨⟨Z264,(R (R Z4272 u20 20) u32 32),Z264,Z264⟩,⟨Z1173,(R (R Z5366 u20 20) u32 32),Z1173,Z1173⟩,⟨Z2133,(R Z6823 u88 88),Z2133,Z2133⟩,(R u124 Z3030 124)⟩,⟨⟨(R u1 Z408 1),Z4704,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1406,Z5641,Z1406,Z1406⟩,⟨(R u109 Z2323 109),Z7024,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3300⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4903,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u93 Z1536 93),Z6068,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2519 113),Z7589,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3585⟩⟩,⟨⟨⟨Z87,Z4016,Z87,Z87⟩,⟨Z1019,Z5097,Z1019,Z1019⟩,⟨Z1948,Z6628,Z1948,Z1948⟩,(R u120 Z2818 120)⟩,⟨⟨Z290,Z4343,Z290,Z290⟩,⟨Z1254,Z5448,Z1254,Z1254⟩,⟨Z2182,Z6848,Z2182,Z2182⟩,(R u124 Z3096 124)⟩,⟨⟨Z489,(R Z4757 u32 32),Z489,Z489⟩,⟨(R u124 Z1446 124),(R Z5720 u32 32),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2358 109),Z7139,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3337⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4941 u20 20) u32 32),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6180,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R Z7666 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4079 u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1070 93),(R Z5142 u32 32),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1975,Z6718,Z1975,Z1975⟩,(R u120 (R Z2890 u88 88) 120)⟩,⟨⟨(R u79 Z340 79),(R Z4519 u32 32),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1323,Z5498,Z1323,Z1323⟩,⟨Z2231,Z6892,Z2231,Z2231⟩,Z3181⟩,⟨⟨Z508,Z4804,Z508,Z508⟩,⟨(R u29 Z1471 29),Z5801,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2409 109),Z7311,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3458⟩,⟨⟨(R u16 Z788 16),Z4970,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u36 Z1723 36),Z6372,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2605 113),Z7744,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,(R Z5011 u32 32),Z926,Z926⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z6492 u88 88),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u1 Z195 1),Z4167,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),(R (R Z5329 u20 20) u32 32),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 Z2070 120),Z6760,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u124 Z2985 124)⟩,⟨⟨Z376,Z4667,Z376,Z376⟩,⟨Z1360,Z5579,Z1360,Z1360⟩,⟨(R u45 Z2299 45),Z6991,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3263⟩,⟨⟨(R u79 Z557 79),(R Z4858 u32 32),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1508 29),Z5996,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2493 49),Z7533,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3888,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z962,(R (R Z5077 u20 20) u32 32),Z962,Z962⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6580,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u120 Z2773 120)⟩,⟨⟨Z275,(R Z4292 u20 20),Z275,Z275⟩,⟨(R Z1195 u88 88),(R (R Z5372 u20 20) u32 32),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u44 Z2140 44),Z6831,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u65 Z446 65),(R Z4735 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,(R Z5658 u32 32),Z1410,Z1410⟩,⟨(R u45 Z2330 45),Z7084,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u120 Z3304 120)⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4908,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u29 Z1566 29),Z6084,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),Z7604,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4030,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1029,Z5106,Z1029,Z1029⟩,⟨Z1954,Z6668,Z1954,Z1954⟩,(R u120 Z2867 120)⟩,⟨⟨Z294,Z4367,Z294,Z294⟩,⟨(R u93 Z1281 93),(R Z5457 u32 32),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2186 u108 108),Z6853,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z496,Z4763,Z496,Z496⟩,⟨Z1450,(R Z5733 u32 32),Z1450,Z1450⟩,⟨(R u109 Z2362 109),Z7207,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3373⟩,⟨⟨Z714,(R Z4951 u20 20),Z714,Z714⟩,⟨(R (R Z1657 u80 80) u88 88),Z6212,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),Z7696,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3704⟩⟩,⟨⟨⟨Z141,Z4099,Z141,Z141⟩,⟨(R u93 Z1083 93),Z5158,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1987 39),Z6722,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u49 Z2895 49)⟩,⟨⟨Z354,(R Z4531 u32 32),Z354,Z354⟩,⟨Z1332,(R Z5521 u32 32),Z1332,Z1332⟩,⟨(R Z2236 u108 108),Z6913,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3203⟩,⟨⟨Z512,Z4817,Z512,Z512⟩,⟨(R u29 Z1478 29),Z5810,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z7362,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3491⟩,⟨⟨(R (R u16 (R Z802 u15 15) 16) u32 32),Z4978,(R (R u16 (R Z802 u15 15) 16) u32 32),(R (R u16 (R Z802 u15 15) 16) u32 32)⟩,⟨(R Z1759 u100 100),Z6392,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2615 113),Z7765,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z930,Z5028,Z930,Z930⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6524,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,Z2743⟩,⟨⟨(R u65 Z232 65),(R Z4254 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,(R (R Z5341 u20 20) u32 32),Z1148,Z1148⟩,⟨Z2083,Z6796,Z2083,Z2083⟩,Z2991⟩,⟨⟨Z392,Z4674,Z392,Z392⟩,⟨Z1382,(R Z5601 u32 32),Z1382,Z1382⟩,⟨(R u109 Z2313 109),Z6997,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u44 Z569 44),Z4874,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1528 93),Z6016,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z7537,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3979,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z979,(R Z5083 u20 20),Z979,Z979⟩,⟨Z1924,Z6596,Z1924,Z1924⟩,Z2777⟩,⟨⟨Z282,(R Z4306 u20 20),Z282,Z282⟩,⟨(R Z1199 u88 88),(R Z5411 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2152 44),Z6839,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u124 Z3080 124)⟩,⟨⟨Z471,Z4742,Z471,Z471⟩,⟨Z1416,Z5675,Z1416,Z1416⟩,⟨(R u45 Z2334 45),Z7091,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z599,Z4915,Z599,Z599⟩,⟨(R u93 (R u79 Z1582 79) 93),Z6100,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2529 49),(R Z7642 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4047,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1036 u88 88),Z5121,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1963,Z6692,Z1963,Z1963⟩,(R u120 Z2872 120)⟩,⟨⟨Z298,(R Z4427 u32 32),Z298,Z298⟩,⟨(R u93 Z1293 93),(R Z5463 u32 32),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2191 44),Z6862,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z500,(R Z4785 u20 20),Z500,Z500⟩,⟨(R u124 Z1454 124),(R Z5741 u32 32),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2381,Z7256,Z2381,Z2381⟩,Z3417⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z4955 u32 32),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6272,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),Z7711,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3721⟩⟩,⟨⟨⟨Z173,Z4115,Z173,Z173⟩,⟨Z1105,Z5172,Z1105,Z1105⟩,⟨(R u39 Z1999 39),Z6729,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u113 Z2928 113)⟩,⟨⟨Z359,(R Z4536 u32 32),Z359,Z359⟩,⟨Z1345,Z5531,Z1345,Z1345⟩,⟨(R Z2240 u108 108),Z6961,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3208⟩,⟨⟨Z541,Z4829,Z541,Z541⟩,⟨(R u93 Z1486 93),Z5846,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z7394,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4985,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1763,Z6412,Z1763,Z1763⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7774,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z906 u20 20),Z4996,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6444,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2667 120),Z7790,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z184,Z4138,Z184,Z184⟩,⟨Z1119,Z5182,Z1119,Z1119⟩,⟨(R u39 (R u36 Z2031 36) 39),Z6739,(R u39 (R u36 Z2031 36) 39),(R u39 (R u36 Z2031 36) 39)⟩,Z2965⟩,⟨⟨Z365,Z4599,Z365,Z365⟩,⟨Z1353,(R Z5540 u32 32),Z1353,Z1353⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6971 u88 88),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3234⟩,⟨⟨Z546,Z4842,Z546,Z546⟩,⟨(R u93 Z1493 93),Z5964,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7513,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,Z5045,Z936,Z936⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6552,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,(R u120 Z2762 120)⟩,⟨⟨Z261,(R Z4266 u20 20),Z261,Z261⟩,⟨Z1167,(R Z5357 u20 20),Z1167,Z1167⟩,⟨(R u109 Z2116 109),Z6817,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3026 124)⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4691,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1389,Z5618,Z1389,Z1389⟩,⟨(R u109 Z2319 109),Z7008,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u44 Z575 44),Z4889,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1533 93),Z6052,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),Z7545,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4007 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z988,(R Z5091 u32 32),Z988,Z988⟩,⟨Z1945,Z6616,Z1945,Z1945⟩,(R u39 Z2807 39)⟩,⟨⟨Z287,Z4319,Z287,Z287⟩,⟨(R (R Z1224 u20 20) u56 56),Z5438,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2179,Z6845,Z2179,Z2179⟩,(R u124 Z3089 124)⟩,⟨⟨Z483,Z4750,Z483,Z483⟩,⟨Z1442,Z5707,Z1442,Z1442⟩,⟨(R u45 Z2339 45),Z7127,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3325⟩,⟨⟨(R Z615 u108 108),(R Z4938 u20 20),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6148,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2550 113),(R Z7654 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4068,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1041 u88 88),Z5137,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1972,Z6712,Z1972,Z1972⟩,(R u120 Z2883 120)⟩,⟨⟨Z329,(R Z4471 u32 32),Z329,Z329⟩,⟨Z1317,Z5493,Z1317,Z1317⟩,⟨Z2215,Z6887,Z2215,Z2215⟩,Z3158⟩,⟨⟨Z505,(R Z4794 u20 20),Z505,Z505⟩,⟨(R u124 Z1459 124),Z5796,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7279,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3454⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4965,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6360,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),Z7740,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3855,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,(R Z5006 u32 32),Z922,Z922⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z6464 u88 88),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2713 113),Z7814,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4148 u32 32),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1140,(R (R Z5316 u20 20) u32 32),Z1140,Z1140⟩,⟨(R u39 (R u36 Z2037 36) 39),Z6753,(R u39 (R u36 Z2037 36) 39),(R u39 (R u36 Z2037 36) 39)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u16 Z370 16),Z4652,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1357,Z5567,Z1357,Z1357⟩,⟨(R u44 Z2255 44),(R Z6976 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3259⟩,⟨⟨(R u79 Z551 79),(R Z4853 u32 32),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1505 29),(R Z5984 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7525,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z958 u20 20),(R Z5074 u20 20),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u36 Z1837 36),Z6565,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2770⟩,⟨⟨Z267,(R Z4278 u20 20),Z267,Z267⟩,⟨Z1186,(R (R Z5367 u20 20) u32 32),Z1186,Z1186⟩,⟨Z2136,(R Z6828 u88 88),Z2136,Z2136⟩,(R u124 Z3031 124)⟩,⟨⟨(R u65 Z434 65),Z4707,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R Z5654 u32 32),Z1407,Z1407⟩,⟨(R u109 Z2325 109),Z7026,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨(R u44 Z580 44),(R Z4905 u20 20),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1552,Z6071,Z1552,Z1552⟩,⟨(R u113 Z2521 113),Z7596,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3589⟩⟩,⟨⟨⟨Z88,Z4024,Z88,Z88⟩,⟨Z1023,Z5101,Z1023,Z1023⟩,⟨Z1949,Z6656,Z1949,Z1949⟩,(R u120 Z2820 120)⟩,⟨⟨Z291,Z4347,Z291,Z291⟩,⟨(R u29 Z1255 29),Z5449,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2183 u108 108),Z6850,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z491,Z4759,Z491,Z491⟩,⟨Z1447,(R Z5723 u32 32),Z1447,Z1447⟩,⟨(R u109 Z2359 109),Z7144,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3339⟩,⟨⟨Z671,(R Z4946 u20 20),Z671,Z671⟩,⟨(R Z1654 u88 88),Z6192,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2554 113),(R Z7677 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4080 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),(R Z5143 u32 32),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1976,(R Z6719 u88 88),Z1976,Z1976⟩,(R u120 (R Z2891 u88 88) 120)⟩,⟨⟨(R u79 Z343 79),(R Z4520 u32 32),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1327,Z5502,Z1327,Z1327⟩,⟨Z2232,Z6895,Z2232,Z2232⟩,Z3182⟩,⟨⟨Z509,Z4806,Z509,Z509⟩,⟨(R u29 Z1472 29),Z5802,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2411 109),Z7312,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3469⟩,⟨⟨(R u16 Z790 16),Z4972,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1737,Z6380,Z1737,Z1737⟩,⟨(R u113 Z2612 113),Z7747,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,Z5022,Z927,Z927⟩,⟨(R u36 Z1824 36),Z6496,(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2731⟩,⟨⟨(R u65 Z221 65),Z4171,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1145 u88 88),(R Z5331 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u120 Z2072 120),Z6763,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u124 Z2986 124)⟩,⟨⟨Z380,Z4668,Z380,Z380⟩,⟨Z1368,Z5586,Z1368,Z1368⟩,⟨(R u45 Z2305 45),Z6992,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3264⟩,⟨⟨Z562,Z4869,Z562,Z562⟩,⟨(R u29 Z1509 29),Z6000,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2495 49),Z7534,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3902,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z967,(R Z5079 u20 20),Z967,Z967⟩,⟨(R u109 Z1905 109),Z6584,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u120 Z2774 120)⟩,⟨⟨Z276,(R Z4294 u20 20),Z276,Z276⟩,⟨(R Z1196 u88 88),(R Z5385 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2146,Z6833,Z2146,Z2146⟩,(R u124 Z3035 124)⟩,⟨⟨(R u65 Z447 65),Z4736,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,(R Z5661 u32 32),Z1411,Z1411⟩,⟨(R u45 Z2331 45),Z7086,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u120 Z3305 120)⟩,⟨⟨(R u44 Z585 44),(R Z4910 u32 32),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1568 29),Z6088,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),Z7611,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4031,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1030,Z5108,Z1030,Z1030⟩,⟨Z1956,Z6672,Z1956,Z1956⟩,(R u120 Z2868 120)⟩,⟨⟨Z295,(R Z4379 u32 32),Z295,Z295⟩,⟨(R u93 Z1286 93),(R Z5458 u32 32),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2187,Z6854,Z2187,Z2187⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z497,Z4766,Z497,Z497⟩,⟨Z1451,(R Z5736 u32 32),Z1451,Z1451⟩,⟨(R u109 Z2363 109),(R Z7227 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3378⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4952,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6224,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),Z7697,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4100,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1091,Z5159,Z1091,Z1091⟩,⟨(R u39 Z1989 39),Z6723,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u49 Z2901 49)⟩,⟨⟨(R u16 Z355 16),(R Z4532 u32 32),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1337,Z5526,Z1337,Z1337⟩,⟨(R Z2237 u108 108),Z6916,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3205⟩,⟨⟨Z522,Z4819,Z522,Z522⟩,⟨(R u29 Z1483 29),Z5841,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z7364,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4979,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1760 u100 100),Z6396,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2616 113),Z7767,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z931,Z5036,Z931,Z931⟩,⟨(R u36 Z1828 36),Z6532,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2751⟩,⟨⟨(R u65 Z233 65),(R Z4256 u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1153,(R Z5343 u20 20),Z1153,Z1153⟩,⟨(R u45 Z2084 45),Z6797,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2997⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4675,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1383,(R Z5602 u32 32),Z1383,Z1383⟩,⟨(R u109 Z2314 109),Z6999,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u16 Z571 16),Z4875,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1529 93),Z6020,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),Z7538,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3991,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z980,(R Z5086 u20 20),Z980,Z980⟩,⟨Z1937,Z6599,Z1937,Z1937⟩,Z2778⟩,⟨⟨Z283,(R Z4308 u20 20),Z283,Z283⟩,⟨Z1200,(R Z5420 u32 32),Z1200,Z1200⟩,⟨Z2156,Z6840,Z2156,Z2156⟩,(R u124 Z3082 124)⟩,⟨⟨Z472,Z4744,Z472,Z472⟩,⟨(R (R Z1437 u20 20) u60 60),Z5678,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2335 45),Z7106,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u124 Z3309 124)⟩,⟨⟨Z605,Z4916,Z605,Z605⟩,⟨(R u93 Z1583 93),Z6120,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2530 49),(R Z7643 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4051,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1037 u88 88),(R Z5127 u32 32),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1965,Z6700,Z1965,Z1965⟩,(R u120 Z2874 120)⟩,⟨⟨Z299,Z4447,Z299,Z299⟩,⟨(R u93 Z1299 93),Z5474,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2197 44),Z6873,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z501,(R Z4786 u20 20),Z501,Z501⟩,⟨(R u124 Z1455 124),(R Z5742 u32 32),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2382,Z7257,Z2382,Z2382⟩,Z3422⟩,⟨⟨(R Z722 u77 77),Z4957,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6276,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),Z7729,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3722⟩⟩,⟨⟨⟨Z175,Z4116,Z175,Z175⟩,⟨Z1107,Z5176,Z1107,Z1107⟩,⟨(R u39 Z2001 39),Z6730,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u16 Z361 16),(R Z4547 u32 32),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1347,(R Z5533 u32 32),Z1347,Z1347⟩,⟨Z2241,Z6962,Z2241,Z2241⟩,Z3209⟩,⟨⟨Z542,Z4831,Z542,Z542⟩,⟨(R u93 Z1488 93),Z5852,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z7492,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4989,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,Z6416,Z1765,Z1765⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7775,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3843,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z907 u20 20),Z5000,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1815 u100 100),Z6448,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z7793,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z188,(R Z4145 u32 32),Z188,Z188⟩,⟨Z1120,Z5192,Z1120,Z1120⟩,⟨(R u39 Z2032 39),Z6747,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u16 Z367 16),Z4603,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1354,(R Z5541 u32 32),Z1354,Z1354⟩,⟨(R u44 Z2249 44),(R Z6972 u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3235⟩,⟨⟨Z547,Z4848,Z547,Z547⟩,⟨(R u93 Z1495 93),Z5968,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7514,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3531⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨Z953,Z5049,Z953,Z953⟩,⟨(R u36 Z1834 36),Z6556,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u120 Z2763 120)⟩,⟨⟨Z262,(R Z4267 u20 20),Z262,Z262⟩,⟨Z1170,(R Z5358 u20 20),Z1170,Z1170⟩,⟨(R u109 Z2121 109),(R Z6819 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3028 124)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4692,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1394,Z5620,Z1394,Z1394⟩,⟨(R u109 Z2320 109),Z7015,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u16 Z576 16),Z4892,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1534 93),(R Z6056 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),Z7587,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4008 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1017,Z5095,Z1017,Z1017⟩,⟨Z1946,Z6620,Z1946,Z1946⟩,(R u120 Z2815 120)⟩,⟨⟨Z288,(R Z4327 u32 32),Z288,Z288⟩,⟨(R (R (R Z1226 u20 20) u32 32) u56 56),Z5441,(R (R (R Z1226 u20 20) u32 32) u56 56),(R (R (R Z1226 u20 20) u32 32) u56 56)⟩,⟨Z2180,Z6846,Z2180,Z2180⟩,(R u124 Z3091 124)⟩,⟨⟨Z486,(R Z4752 u20 20),Z486,Z486⟩,⟨(R u124 Z1443 124),(R Z5718 u32 32),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2356 109),Z7128,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3328⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4939 u20 20),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1594 93),Z6156,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2551 113),(R Z7655 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4075,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1042,(R Z5139 u32 32),Z1042,Z1042⟩,⟨Z1973,Z6713,Z1973,Z1973⟩,(R u120 (R Z2888 u88 88) 120)⟩,⟨⟨(R u79 Z331 79),(R Z4472 u32 32),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1321,Z5494,Z1321,Z1321⟩,⟨Z2229,Z6890,Z2229,Z2229⟩,Z3169⟩,⟨⟨Z506,(R Z4798 u20 20),Z506,Z506⟩,⟨Z1460,Z5797,Z1460,Z1460⟩,⟨(R u45 Z2394 45),Z7289,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3455⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4966,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6364,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),Z7742,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3857,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z923,(R Z5007 u32 32),Z923,Z923⟩,⟨(R u36 Z1821 36),(R Z6472 u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2714 113),Z7816,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z192 u100 100),Z4155,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1142 u88 88),(R Z5322 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z2039 39),Z6755,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 Z2983 124)⟩,⟨⟨Z372,Z4655,Z372,Z372⟩,⟨Z1358,Z5575,Z1358,Z1358⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6981 u88 88),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3260⟩,⟨⟨(R u79 Z555 79),(R Z4854 u32 32),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1506 29),Z5988,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),Z7530,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z959 u20 20),(R Z5075 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6568,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,(R u120 Z2771 120)⟩,⟨⟨Z268,(R Z4286 u20 20),Z268,Z268⟩,⟨Z1190,(R (R Z5368 u20 20) u32 32),Z1190,Z1190⟩,⟨(R u44 Z2138 44),Z6829,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u124 Z3032 124)⟩,⟨⟨(R u65 Z440 65),Z4708,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,(R Z5656 u32 32),Z1408,Z1408⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7041 u88 88),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u44 Z581 44),Z4906,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1553,Z6072,Z1553,Z1553⟩,⟨Z2522,Z7597,Z2522,Z2522⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4027,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1024,Z5103,Z1024,Z1024⟩,⟨Z1950,Z6660,Z1950,Z1950⟩,(R u120 Z2822 120)⟩,⟨⟨Z292,Z4351,Z292,Z292⟩,⟨(R u29 Z1266 29),Z5452,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2184 u108 108),Z6851,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z3100 124)⟩,⟨⟨Z492,Z4761,Z492,Z492⟩,⟨(R u124 Z1448 124),(R Z5724 u32 32),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2360 109),Z7151,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3351⟩,⟨⟨(R u16 Z682 16),(R Z4947 u20 20),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1655 u80 80),Z6196,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),Z7688,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4087,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1077 93),(R Z5146 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1983 39),Z6720,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u120 (R Z2892 u88 88) 120)⟩,⟨⟨(R Z349 u103 103),(R Z4527 u32 32),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1328,(R Z5510 u32 32),Z1328,Z1328⟩,⟨Z2233,(R Z6905 u88 88),Z2233,Z2233⟩,Z3183⟩,⟨⟨Z510,Z4807,Z510,Z510⟩,⟨(R u29 Z1473 29),Z5806,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z7352,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3488⟩,⟨⟨(R u16 Z792 16),Z4973,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1755,Z6384,Z1755,Z1755⟩,⟨(R u113 Z2613 113),Z7758,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,Z5023,Z928,Z928⟩,⟨(R u36 Z1825 36),Z6500,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2734⟩,⟨⟨(R u65 Z226 65),Z4183,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1146,(R Z5335 u20 20),Z1146,Z1146⟩,⟨(R u120 Z2076 120),(R Z6767 u88 88),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u124 Z2987 124)⟩,⟨⟨Z383,Z4671,Z383,Z383⟩,⟨Z1369,(R Z5587 u32 32),Z1369,Z1369⟩,⟨(R u45 Z2310 45),Z6993,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3267⟩,⟨⟨Z565,Z4870,Z565,Z565⟩,⟨(R u29 Z1510 29),Z6008,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),Z7535,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3975,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R Z5081 u20 20),Z969,Z969⟩,⟨(R u109 Z1906 109),Z6588,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u120 Z2775 120)⟩,⟨⟨Z277,(R Z4295 u20 20),Z277,Z277⟩,⟨(R Z1197 u88 88),(R Z5403 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u44 Z2150 44),Z6835,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3051⟩,⟨⟨(R Z455 u77 77),Z4738,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1412,(R Z5662 u32 32),Z1412,Z1412⟩,⟨(R u45 Z2332 45),Z7087,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3306⟩,⟨⟨Z593,Z4912,Z593,Z593⟩,⟨(R u93 Z1580 93),Z6096,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2527 49),Z7629,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4032,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1031,Z5109,Z1031,Z1031⟩,⟨Z1960,Z6680,Z1960,Z1960⟩,(R u120 Z2869 120)⟩,⟨⟨Z296,Z4399,Z296,Z296⟩,⟨(R u93 Z1287 93),(R Z5459 u32 32),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2188 u108 108),Z6855,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z498,Z4767,Z498,Z498⟩,⟨(R u124 Z1452 124),(R Z5737 u32 32),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2364 109),Z7248,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3399⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4953,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1659,Z6231,Z1659,Z1659⟩,⟨Z2574,Z7699,Z2574,Z2574⟩,Z3718⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4103,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1095,Z5160,Z1095,Z1095⟩,⟨(R u39 Z1996 39),Z6725,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u49 Z2902 49)⟩,⟨⟨Z356,(R Z4534 u32 32),Z356,Z356⟩,⟨Z1341,Z5527,Z1341,Z1341⟩,⟨(R Z2238 u108 108),Z6950,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3206⟩,⟨⟨Z536,Z4824,Z536,Z536⟩,⟨(R u93 Z1484 93),Z5842,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,Z7369,Z2435,Z2435⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4980 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1761 u100 100),Z6400,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2617 113),Z7770,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,Z5040,Z932,Z932⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6536,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,Z2754⟩,⟨⟨(R Z244 u77 77),(R Z4259 u20 20),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1154,(R Z5345 u20 20),Z1154,Z1154⟩,⟨Z2107,Z6798,Z2107,Z2107⟩,Z2999⟩,⟨⟨(R Z401 u80 80),Z4676,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1384,(R Z5603 u32 32),Z1384,Z1384⟩,⟨(R u109 Z2315 109),Z7003,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3294⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4883,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u93 Z1530 93),Z6024,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2509 113),Z7540,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3995,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z983,(R Z5087 u20 20),Z983,Z983⟩,⟨Z1940,Z6600,Z1940,Z1940⟩,Z2780⟩,⟨⟨Z284,(R Z4312 u20 20),Z284,Z284⟩,⟨Z1204,Z5426,Z1204,Z1204⟩,⟨Z2161,Z6842,Z2161,Z2161⟩,(R u124 Z3083 124)⟩,⟨⟨Z475,Z4745,Z475,Z475⟩,⟨(R (R (R Z1438 u20 20) u32 32) u60 60),Z5688,(R (R (R Z1438 u20 20) u32 32) u60 60),(R (R (R Z1438 u20 20) u32 32) u60 60)⟩,⟨(R u45 Z2336 45),(R Z7107 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u120 Z3310 120)⟩,⟨⟨(R Z612 u80 80),Z4919,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1590 93),Z6132,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),(R Z7644 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4058 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1038 u88 88),Z5129,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1966,Z6705,Z1966,Z1966⟩,(R u120 Z2877 120)⟩,⟨⟨Z300,Z4451,Z300,Z300⟩,⟨Z1304,Z5476,Z1304,Z1304⟩,⟨(R u44 Z2198 44),Z6877,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z502,(R Z4787 u20 20),Z502,Z502⟩,⟨Z1456,(R Z5745 u32 32),Z1456,Z1456⟩,⟨(R u45 Z2383 45),Z7259,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3427⟩,⟨⟨(R u79 Z767 79),Z4959,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6292,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),Z7733,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3733⟩⟩,⟨⟨⟨Z178,Z4119,Z178,Z178⟩,⟨Z1108,Z5177,Z1108,Z1108⟩,⟨(R u39 Z2002 39),(R Z6736 u88 88),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u16 Z362 16),(R Z4548 u32 32),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1348,(R Z5535 u32 32),Z1348,Z1348⟩,⟨(R u44 Z2243 44),Z6965,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3211⟩,⟨⟨(R u79 Z543 79),Z4832,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u93 Z1489 93),Z5868,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2469,Z7493,Z2469,Z2469⟩,Z3501⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4990,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u39 (R u36 Z1770 36) 39),Z6420,(R u39 (R u36 Z1770 36) 39),(R u39 (R u36 Z1770 36) 39)⟩,⟨(R u120 Z2661 120),Z7782,(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26099 ok26099)
