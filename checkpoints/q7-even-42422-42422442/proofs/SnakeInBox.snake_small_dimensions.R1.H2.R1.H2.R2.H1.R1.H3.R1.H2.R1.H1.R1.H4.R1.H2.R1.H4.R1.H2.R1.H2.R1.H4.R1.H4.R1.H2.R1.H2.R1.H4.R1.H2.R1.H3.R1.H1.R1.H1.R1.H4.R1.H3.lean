import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s27813 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1144008871808360492) (lf 548869) (lf 548869)) (node (lf 7449600047) (lf 9297978762848117375020) (lf 7449600047) (lf 7449600047)) (node (lf 16309182611) (lf 1071946881670430756) (lf 16309182611) (lf 16309182611)) (lf 9372063017957968363702)) (node (node (lf 5167489035) (lf 1144024264971190339) (lf 5167489035) (lf 5167489035)) (node (lf 1107989974220161174) (lf 8264961099116549947444) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 794717) (lf 114359611883600) (lf 794717) (lf 794717)) (lf 1157564758855778496)) (node (node (lf 14161207443) (lf 7822203192758487072784) (lf 14161207443) (lf 14161207443)) (node (lf 17114341567) (lf 138551351017536) (lf 17114341567) (lf 17114341567)) (node (lf 7852564549) (lf 882782498684698636) (lf 7852564549) (lf 7852564549)) (lf 3293515)) (node (node (lf 88255274414894044026257412) (lf 7822230222052832739358) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107132035209) (lf 1098963530357309448) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943791) (lf 5906153528) (lf 16040943791) (lf 16040943791)) (lf 878288798419763216))) (node (node (node (lf 1597579) (lf 1144009971319988270) (lf 1597579) (lf 1597579)) (node (lf 385041) (lf 9371864818334892130348) (lf 385041) (lf 385041)) (node (lf 1098995421161226388) (lf 1062940781927301158) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153058410315284712)) (node (node (lf 918828891648401546) (lf 14228676692) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 516147) (lf 136351522422836) (lf 516147) (lf 516147)) (node (lf 8523620447) (lf 17181925464) (lf 8523620447) (lf 8523620447)) (lf 3211529)) (node (node (lf 954862087049461892) (lf 9297978747454954586128) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1614019) (lf 9371900864724097204300) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 9076536757075279380502) (lf 6912794663) (lf 6912794663)) (lf 3391835)) (node (node (lf 3825524773) (lf 7822284265248361283614) (lf 3825524773) (lf 3825524773)) (node (lf 1679437) (lf 936833944040112140) (lf 1679437) (lf 1679437)) (node (lf 68727329415253) (lf 936856480538820676) (lf 68727329415253) (lf 68727329415253)) (lf 918813493921603600))) (node (node (node (lf 13221666949) (lf 954863182198366262) (lf 13221666949) (lf 13221666949)) (node (lf 31339638579221) (lf 98967723868206) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288969) (lf 138004682096696) (lf 6510288969) (lf 6510288969)) (lf 141304224719085)) (node (node (lf 11745239183) (lf 16912449603) (lf 11745239183) (lf 11745239183)) (node (lf 2056363) (lf 116560447045686) (lf 2056363) (lf 2056363)) (node (lf 1585320401323098192) (lf 747672308692598792) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3359007)) (node (node (lf 1302683) (lf 116557896908816) (lf 1302683) (lf 1302683)) (node (lf 125908377182341) (lf 138553498501216) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 747687704002871332) (lf 1925227) (lf 1925227)) (lf 3178861)) (node (node (lf 860169) (lf 9298113863140357341214) (lf 860169) (lf 860169)) (node (lf 8707800064226900869260) (lf 85222083723284) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104933028069) (lf 140753058463814) (lf 139104933028069) (lf 139104933028069)) (lf 878297595452440606))) (node (node (node (lf 9740205138888510980100) (lf 12885426211) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1098977826827436180) (lf 112161863598126) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056413) (lf 140750642962500) (lf 2056413) (lf 2056413)) (lf 9445881521099197104318)) (node (node (lf 44531361882121) (lf 7822131135164449013776) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685058221) (lf 9298059838636526469184) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 936823494653034504) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 1581215) (lf 7822194193255813709854) (lf 1581215) (lf 1581215)) (node (lf 48933166964745) (lf 1130494775062216712) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307900154029) (lf 140748494782500) (lf 130307900154029) (lf 130307900154029)) (lf 3252619)) (node (node (lf 7315234829) (lf 9297942734051098345516) (lf 7315234829) (lf 7315234829)) (node (lf 53331750395921) (lf 1062934734277804054) (lf 53331750395921) (lf 53331750395921)) (lf 8523817079) (lf 878297596391964716)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878301994572759086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015105872015) (lf 8265006130714777223212) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327403610181) (lf 91269867438118) (lf 64327403610181) (lf 64327403610181)) (lf 1144050111280365750)) (node (node (lf 5167489029) (lf 1008918479804039244) (lf 5167489029) (lf 5167489029)) (node (lf 3825655861) (lf 7822284277342989189172) (lf 3825655861) (lf 3825655861)) (node (lf 8389369933) (lf 1062963871671484496) (lf 8389369933) (lf 8389369933)) (lf 3195139)) (node (node (lf 3556941843) (lf 9371729694952907980816) (lf 3556941843) (lf 3556941843)) (node (lf 12819226783) (lf 9372081002112122585152) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 140746884317196) (lf 15638241445) (lf 15638241445)) (lf 3244369)) (node (node (lf 1026915284114751620) (lf 9297969747952281223198) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127556839309448) (lf 140754333794312) (lf 127556839309448) (lf 127556839309448)) (node (lf 17114718383) (lf 127550328864824) (lf 17114718383) (lf 17114718383)) (lf 878297594512916496))) (node (node (node (lf 2483101701) (lf 954862082686738484) (lf 2483101701) (lf 2483101701)) (node (lf 4362444817) (lf 9371900847131911159852) (lf 4362444817) (lf 4362444817)) (node (lf 5973368855) (lf 138001863180344) (lf 5973368855) (lf 5973368855)) (lf 140754200461544)) (node (node (lf 17043571204107) (lf 1144030862041055299) (lf 17043571204107) (lf 17043571204107)) (node (lf 1548467) (lf 7527136373262611120182) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 1130538761970434152) (lf 8523603999) (lf 8523603999)) (lf 3244303)) (node (node (lf 3691241495) (lf 105562780467216) (lf 3691241495) (lf 3691241495)) (node (lf 46734412161093) (lf 139651667968076) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 7674728322658879438870) (lf 16577847527) (lf 16577847527)) (lf 3318163)) (node (node (lf 319497) (lf 9298023791147809767454) (lf 319497) (lf 319497)) (node (lf 59928551710733) (lf 1062934733606715404) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528305913909) (lf 1044942872669519940) (lf 66528305913909) (lf 66528305913909)) (lf 1008913528579162128))) (node (node (node (lf 4764803079) (lf 1116992771199623222) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864357) (lf 100067235512366) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526963769429) (lf 17181925432) (lf 66526963769429) (lf 66526963769429)) (lf 9445872513900345131196)) (node (node (lf 96217938911367) (lf 17046683715) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362575925) (lf 123157516910646) (lf 4362575925) (lf 4362575925)) (node (lf 17248821469) (lf 8707610875103090622472) (lf 17248821469) (lf 17248821469)) (lf 3522847)) (node (node (lf 156136825651220) (lf 123154966773776) (lf 156136825651220) (lf 156136825651220)) (node (lf 8412670170696942895236) (lf 9372081019704308629600) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960523) (lf 936838887815708708) (lf 7449960523) (lf 7449960523)) (lf 3342701)) (node (node (lf 90068884478223274941366282) (lf 9298167906335885885470) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845521) (lf 85222083985428) (lf 16040845521) (lf 16040845521)) (node (lf 136905641205941) (lf 1044949469739286608) (lf 136905641205941) (lf 136905641205941)) (lf 918821190502998046))) (node (node (node (lf 13490069641) (lf 1116998268757762112) (lf 13490069641) (lf 13490069641)) (node (lf 65424767508519) (lf 9298113871936450363438) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056415) (lf 10402594886) (lf 2056415) (lf 2056415)) (lf 141304359002305)) (node (node (lf 9731956877) (lf 9371657637358869921808) (lf 9731956877) (lf 9731956877)) (node (lf 4362592311) (lf 9150503900445091135552) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 936823495189987336) (lf 1990887) (lf 1990887)) (lf 3522881)) (node (node (lf 1843393) (lf 9297933719155262193694) (lf 1843393) (lf 1843393)) (node (lf 44535120437257) (lf 1130511267736879112) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127393965) (lf 1153049058962374692) (lf 139104127393965) (lf 139104127393965)) (lf 3375485)) (node (node (lf 130303739076749) (lf 7527082324569524437036) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432137) (lf 90170355810340) (lf 14027432137) (lf 14027432137)) (lf 69826975260727) (lf 864785690750451747)))) (node (node (node (node (lf 1335429) (lf 918841538044854318) (lf 1335429) (lf 1335429)) (node (lf 1071952929991475342) (lf 9371810775139363586092) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632900) (lf 91269867552806) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 66528440295513)) (node (node (lf 112709673787531) (lf 1117004865827602499) (lf 112709673787531) (lf 112709673787531)) (node (lf 8120639543) (lf 9371810779537410097204) (lf 8120639543) (lf 8120639543)) (node (lf 15101305037) (lf 129752774836312) (lf 15101305037) (lf 15101305037)) (lf 3293443)) (node (node (lf 5704687637) (lf 9150395787665754980368) (lf 5704687637) (lf 5704687637)) (node (lf 1441187619047702584) (lf 9371954905720602493000) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 882783598196326414) (lf 16443547845) (lf 16443547845)) (lf 3359063)) (node (node (lf 100617059360903) (lf 7527091324072197799966) (lf 100617059360903) (lf 100617059360903)) (node (lf 7181279307) (lf 738675560435449868) (lf 7181279307) (lf 7181279307)) (node (lf 16577896691) (lf 1108015258624950328) (lf 16577896691) (lf 16577896691)) (lf 819734300642795536))) (node (node (node (lf 9463472261) (lf 13087703092) (lf 9463472261) (lf 9463472261)) (node (lf 92487031301390908245950482) (lf 9371954890327439704108) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7986634775) (lf 138002668585016) (lf 7986634775) (lf 7986634775)) (lf 2089211)) (node (node (lf 25840603750407) (lf 15033172035) (lf 25840603750407) (lf 25840603750407)) (node (lf 1564851) (lf 9150449851752004452406) (lf 1564851) (lf 1564851)) (node (lf 1826975) (lf 1130538762373087342) (lf 1826975) (lf 1826975)) (lf 3277077)) (node (node (lf 10671546503) (lf 109960827043856) (lf 10671546503) (lf 10671546503)) (node (lf 97926681115943859833552900) (lf 123159530176596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196222757368004680) (lf 1153035863883120662) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3514795)) (node (node (lf 7046750217) (lf 9150485867354883948574) (lf 7046750217) (lf 7046750217)) (node (lf 59928551661581) (lf 698140415144149006) (lf 59928551661581) (lf 59928551661581)) (node (lf 112434676557187077582389300) (lf 1153055658179723332) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 1116971880478695440))) (node (node (node (lf 9597689991) (lf 1144021519950659638) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593337380) (lf 7379562416274619760686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778333) (lf 1130517868833275972) (lf 778333) (lf 778333)) (lf 2089087)) (node (node (lf 6420178585566483398790) (lf 1144052852273938499) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 499765) (lf 136351656640566) (lf 499765) (lf 499765)) (node (lf 843843) (lf 74772696727560) (lf 843843) (lf 843843)) (lf 3391797)) (node (node (lf 1288081174635470870) (lf 139647641436176) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 44535120453701) (lf 9372081032898448162936) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 1098968476816965668) (lf 1941613) (lf 1941613)) (lf 3309935)) (node (node (lf 11745452171) (lf 139648580960286) (lf 11745452171) (lf 11745452171)) (node (lf 122059750981774) (lf 1130493676490096662) (lf 122059750981774) (lf 122059750981774)) (node (lf 139104664330421) (lf 1108013059601662040) (lf 139104664330421) (lf 139104664330421)) (lf 10603487262))) (node (node (node (lf 5033287691) (lf 1144019866924638272) (lf 5033287691) (lf 5033287691)) (node (lf 93696104730989123407855654) (lf 9298167915131978907694) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728667) (lf 138004279394374) (lf 1728667) (lf 1728667)) (lf 141304224751841)) (node (node (lf 9731940489) (lf 7527046280379342618640) (lf 9731940489) (lf 9731940489)) (node (lf 4228309039) (lf 9150539929242110165056) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 140746615881736) (lf 1925315) (lf 1925315)) (lf 3227973)) (node (node (lf 417827) (lf 7822203200455068467230) (lf 417827) (lf 417827)) (node (lf 57730333810761) (lf 85221278679048) (lf 57730333810761) (lf 57730333810761)) (node (lf 1135037413930401964) (lf 882796792335859750) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3506557)) (node (node (lf 1062952877763674252) (lf 9297969755648862617644) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14027399313) (lf 90170355925028) (lf 14027399313) (lf 14027399313)) (lf 140204444672243) (lf 918841537910636588)))) (node (node (node (node (lf 1335431) (lf 11677491246) (lf 1335431) (lf 1335431)) (node (lf 385069) (lf 7822338316140471222316) (lf 385069) (lf 385069)) (node (lf 134704470204565) (lf 91269867700262) (lf 134704470204565) (lf 134704470204565)) (lf 141303956300021)) (node (node (lf 112711552868493) (lf 1144026468625399884) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120705081) (lf 116560312827956) (lf 8120705081) (lf 8120705081)) (node (lf 16980353229) (lf 135250333057112) (lf 16980353229) (lf 16980353229)) (lf 3514795)) (node (node (lf 12147925125) (lf 7527091316375616405520) (lf 12147925125) (lf 12147925125)) (node (lf 565315) (lf 9298276015816687157320) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 738671706507608084) (lf 7449944167) (lf 7449944167)) (lf 3539287)) (node (node (lf 1035923583015338118) (lf 9150404802561591132190) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15772262603) (lf 85221546852364) (lf 15772262603) (lf 15772262603)) (node (lf 16577880243) (lf 936856480001867844) (lf 16577880243) (lf 16577880243)) (lf 864770297587589136))) (node (node (node (lf 10000375941) (lf 1144021519816441908) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 9298276000423524368428) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856315781142) (lf 138004279394360) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 68727329366109)) (node (node (lf 96216999387271) (lf 1144037463741677664) (lf 96216999387271) (lf 96216999387271)) (node (lf 1466539) (lf 9150485880549023481910) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517712) (lf 7674584199774221926408) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440925)) (node (node (lf 1237141) (lf 112159850332176) (lf 1237141) (lf 1237141)) (node (lf 117111478853765) (lf 9298276022413756923988) (lf 117111478853765) (lf 117111478853765)) (node (lf 136355080093924) (lf 1153049058022850582) (lf 136355080093924) (lf 136355080093924)) (lf 3260771)) (node (node (lf 3825508361) (lf 9298077834343338311710) (lf 3825508361) (lf 3825508361)) (node (lf 130306155323533) (lf 1044920335231418382) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905641320629) (lf 140751447654470) (lf 136905641320629) (lf 136905641320629)) (lf 1143993478645571600))) (node (node (node (lf 11208351879) (lf 954868679756480547) (lf 11208351879) (lf 11208351879)) (node (lf 134702322458773) (lf 9298023799943902789678) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765696389844770111562) (lf 1130531062973005892) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 141304358953199)) (node (node (lf 44531361898509) (lf 6715326490739862650896) (lf 44531361898509) (lf 44531361898509)) (node (lf 1024061) (lf 9372080996614564446262) (lf 1024061) (lf 1024061)) (node (lf 548899) (lf 882780298453483528) (lf 548899) (lf 548899)) (lf 3359035)) (node (node (lf 14966579351) (lf 6641602572536254922782) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852103) (lf 698140414741495816) (lf 48933703852103) (lf 48933703852103)) (node (lf 68726792233005) (lf 1153029267752779812) (lf 68726792233005) (lf 68726792233005)) (lf 3195253)) (node (node (lf 7315234859) (lf 7084333445201925619756) (lf 7315234859) (lf 7315234859)) (node (lf 130856783528078) (lf 137998776074262) (lf 130856783528078) (lf 130856783528078)) (node (lf 9298276040563618382004) (lf 140753998102616) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 1116979577060089886))) (node (node (node (lf 7453250302387237781643) (lf 13422362691) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802505322663) (lf 139649654702126) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810525) (lf 138005219033158) (lf 1810525) (lf 1810525)) (lf 1157564759124410592)) (node (node (lf 936828446616682632) (lf 9297933711458680799248) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8523341871) (lf 9150593972437638709312) (lf 8523341871) (lf 8523341871)) (node (lf 7315726437) (lf 6125057699778824273932) (lf 7315726437) (lf 7315726437)) (lf 3342663)) (node (node (lf 1466531) (lf 9371729702649489375262) (lf 1466531) (lf 1466531)) (node (lf 99135164195684672269221896) (lf 1062934733338279944) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 69826438291503) (lf 107756837699640) (lf 69826438291503) (lf 69826438291503)) (lf 3408255)) (node (node (lf 3154468903) (lf 7822239236948668891180) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1044925283906158628) (lf 1728595) (lf 1728595)) (lf 136905775440055) (lf 1116987273641295907))))) (node (node (node (node (node (lf 548871) (lf 1144021519279570988) (lf 548871) (lf 548871)) (node (lf 7449468943) (lf 9371765739143089799212) (lf 7449468943) (lf 7449468943)) (node (lf 1089987672217763986) (lf 1098968477287219236) (lf 1089987672217763986) (lf 1089987672217763986)) (lf 1144050661371822262)) (node (node (lf 3020038157) (lf 1144024269602144328) (lf 3020038157) (lf 3020038157)) (node (lf 1107986125593821334) (lf 100067638165556) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241820749) (lf 138002668650576) (lf 6241820749) (lf 6241820749)) (lf 1157563659344150720)) (node (node (lf 14161436819) (lf 95667175669776) (lf 14161436819) (lf 14161436819)) (node (lf 12819292335) (lf 139650862661696) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 1153029266142167052) (lf 15906709733) (lf 15906709733)) (lf 3457357)) (node (node (lf 99517413499013) (lf 8264952079822667284510) (lf 99517413499013) (lf 99517413499013)) (node (lf 127557309112516) (lf 1107970729612066824) (lf 127557309112516) (lf 127557309112516)) (node (lf 17114718439) (lf 135247849635896) (lf 17114718439) (lf 17114718439)) (lf 774698303698001936))) (node (node (node (lf 7158066364012550996100) (lf 864790088998453300) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362461201) (lf 116559775957036) (lf 4362461201) (lf 4362461201)) (node (lf 9003002017000365523092) (lf 1130533259983028262) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140754200477940)) (node (node (lf 918828891447050372) (lf 1117009263874179139) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1007679) (lf 138550545711156) (lf 1007679) (lf 1007679)) (node (lf 6510338079) (lf 1062977065811017832) (lf 6510338079) (lf 6510338079)) (lf 3326217)) (node (node (lf 1237015) (lf 9371765723749927010320) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 123158993305676) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 82468070162454) (lf 16040927463) (lf 16040927463)) (lf 3473755)) (node (node (lf 2617548809) (lf 8265006123018195828766) (lf 2617548809) (lf 2617548809)) (node (lf 59928820162635) (lf 85221547114508) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727329415221) (lf 9002947964452679057476) (lf 68727329415221) (lf 68727329415221)) (lf 918841536031588368))) (node (node (node (lf 13221798021) (lf 12215148598) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864371) (lf 7084369475098456277038) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120967257) (lf 138005084799032) (lf 8120967257) (lf 8120967257)) (lf 141304224653501)) (node (node (lf 96217938911371) (lf 16913031292) (lf 96217938911371) (lf 96217938911371)) (node (lf 2056347) (lf 9150539923744552026166) (lf 2056347) (lf 2056347)) (node (lf 15101321425) (lf 7674593206973476683784) (lf 15101321425) (lf 15101321425)) (lf 3408159)) (node (node (lf 1269907) (lf 9150539902853831098384) (lf 1269907) (lf 1269907)) (node (lf 8412670172896167502018) (lf 139653010145376) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449976939) (lf 8707610890496253411364) (lf 7449976939) (lf 7449976939)) (lf 3195245)) (node (node (lf 7046897673) (lf 9371900839435329765406) (lf 7046897673) (lf 7046897673)) (node (lf 8707854109071898132620) (lf 137998641856532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104933028053) (lf 1108015258624950342) (lf 139104933028053) (lf 139104933028053)) (lf 810734798842003486))) (node (node (node (lf 9731907719) (lf 12886237248) (lf 9731907719) (lf 9731907719)) (node (lf 9002857884217955877012) (lf 9150503890549486485550) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810587) (lf 140754334285892) (lf 1810587) (lf 1810587)) (lf 9408965512754617893054)) (node (node (lf 5435957261) (lf 86871082516496) (lf 5435957261) (lf 5435957261)) (node (lf 16980091061) (lf 9371846814931498893376) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 74772696842248) (lf 1876163) (lf 1876163)) (lf 3375425)) (node (node (lf 1843359) (lf 8264916051025648255006) (lf 1843359) (lf 1843359)) (node (lf 57729259986953) (lf 85221278416904) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127590605) (lf 936838888352776228) (lf 139104127590605) (lf 139104127590605)) (lf 3449251)) (node (node (lf 59926403915789) (lf 9371729710346070769708) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750363153) (lf 1107970730551590934) (lf 53331750363153) (lf 53331750363153)) (lf 69827109511223) (lf 810742495423397932)))) (node (node (node (node (lf 1106053) (lf 900815587817930787) (lf 1106053) (lf 1106053)) (node (lf 131403384938639) (lf 105564659515436) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 137999849816102) (lf 48933972254741) (lf 48933972254741)) (lf 2039929)) (node (node (lf 5167751181) (lf 13690830883) (lf 5167751181) (lf 5167751181)) (node (lf 66524279136309) (lf 8265006135112823734324) (lf 66524279136309) (lf 66524279136309)) (node (lf 761933) (lf 1130538760359821392) (lf 761933) (lf 761933)) (lf 3219847)) (node (node (lf 5704425491) (lf 7084360451406527102992) (lf 5704425491) (lf 5704425491)) (node (lf 17114325167) (lf 112163608428616) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 1153003977508569102) (lf 16443613413) (lf 16443613413)) (lf 3391829)) (node (node (lf 1026919682161262724) (lf 9371756724247253647390) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127557309112456) (lf 698136016963354636) (lf 127557309112456) (lf 127557309112456)) (node (lf 1144045712696983726) (lf 135247849783352) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 810737552788455440))) (node (node (node (lf 4630585349) (lf 1008905279020367907) (lf 4630585349) (lf 4630585349)) (node (lf 532497) (lf 123156845821996) (lf 532497) (lf 532497)) (node (lf 7986683975) (lf 10402447416) (lf 7986683975) (lf 7986683975)) (lf 1024123)) (node (node (lf 17043571204103) (lf 1144030866671910996) (lf 17043571204103) (lf 17043571204103)) (node (lf 1548459) (lf 7822284278442500816950) (lf 1548459) (lf 1548459)) (node (lf 1843423) (lf 140753058881640) (lf 1843423) (lf 1843423)) (lf 3326223)) (node (node (lf 10256632915856606773254) (lf 9150449830861283524624) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 97926090784102505085681668) (lf 9298276018015710412876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911015) (lf 1153029266813255702) (lf 16040911015) (lf 16040911015)) (lf 3375457)) (node (node (lf 860199) (lf 9371810767442782191646) (lf 860199) (lf 860199)) (node (lf 59928820162629) (lf 1130533258238197772) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727329300533) (lf 140750642413636) (lf 68727329300533) (lf 68727329300533)) (lf 10939924496))) (node (node (node (lf 1543626759) (lf 1135007169977540662) (lf 1543626759) (lf 1543626759)) (node (lf 64325255864341) (lf 9150404811357684154414) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426865737) (lf 107762541969476) (lf 66526426865737) (lf 66526426865737)) (lf 9445872513900345000124)) (node (node (lf 10671480967) (lf 17047249022) (lf 10671480967) (lf 10671480967)) (node (lf 4362575917) (lf 9150593966940080570422) (lf 4362575917) (lf 4362575917)) (node (lf 17248821457) (lf 1153012773199069192) (lf 17248821457) (lf 17248821457)) (lf 3326245)) (node (node (lf 156136825651212) (lf 9150593946049359642640) (lf 156136825651212) (lf 156136825651212)) (node (lf 8412670172895966150788) (lf 138555109113976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040960235) (lf 90165859516452) (lf 16040960235) (lf 16040960235)) (lf 3162479)) (node (node (lf 11745468587) (lf 9371954882630858309662) (lf 11745468587) (lf 11745468587)) (node (lf 16040730767) (lf 1044920335634071572) (lf 16040730767) (lf 16040730767)) (node (lf 136905641074869) (lf 1062963868517204048) (lf 136905641074869) (lf 136905641074869)) (lf 918841536971112478))) (node (node (node (lf 900799099506311300) (lf 1135012667535654947) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 65424767508503) (lf 9371900848231422787630) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826971) (lf 8255111238) (lf 1826971) (lf 1826971)) (lf 141304358969569)) (node (node (lf 9731956873) (lf 6715389541134645952528) (lf 9731956873) (lf 9731956873)) (node (lf 4362592303) (lf 9298077853035035983936) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 8560226073697495678984) (lf 1892547) (lf 1892547)) (lf 3547567)) (node (node (lf 123158188507280) (lf 9371720695450234617886) (lf 123158188507280) (lf 123158188507280)) (node (lf 57730333745221) (lf 85221278531592) (lf 57730333745221) (lf 57730333745221)) (node (lf 1135037413930598604) (lf 1044926379994841126) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3391869)) (node (node (lf 846771849111306380) (lf 7822230229749414133804) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206733) (lf 137999715598372) (lf 15101206733) (lf 15101206733)) (lf 8523800679) (lf 878307491996762156)))) (node (node (node (node (lf 1597573) (lf 1008901980485435427) (lf 1597573) (lf 1597573)) (node (lf 1071961176664260750) (lf 7527172396562072010796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632852) (lf 137999849930790) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 66528440164409)) (node (node (lf 112711552835723) (lf 1117004870861127756) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362543157) (lf 7527172400960118521908) (lf 4362543157) (lf 4362543157)) (node (lf 16980386013) (lf 138004547862616) (lf 16980386013) (lf 16980386013)) (lf 3350935)) (node (node (lf 10182981059645083369476) (lf 9297969740255699828752) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 17248559295) (lf 136352864600136) (lf 17248559295) (lf 17248559295)) (node (lf 16443547813) (lf 1153029266276384782) (lf 16443547813) (lf 16443547813)) (lf 3408215)) (node (node (lf 127005875364007) (lf 7822239229252087496734) (lf 127005875364007) (lf 127005875364007)) (node (lf 5167996939) (lf 1130493675819008012) (lf 5167996939) (lf 5167996939)) (node (lf 16443662547) (lf 140753326932024) (lf 16443662547) (lf 16443662547)) (lf 819744752043212816))) (node (node (node (lf 10000343173) (lf 1116991671687995444) (lf 10000343173) (lf 10000343173)) (node (lf 12282405043) (lf 136350985551916) (lf 12282405043) (lf 12282405043)) (node (lf 7986536471) (lf 10402594872) (lf 7986536471) (lf 7986536471)) (lf 2056435)) (node (node (lf 9961448974183116652550) (lf 15033983072) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1564843) (lf 9298023804341949300790) (lf 1564843) (lf 1564843)) (node (lf 17114587295) (lf 675614716802023432) (lf 17114587295) (lf 17114587295)) (lf 3162391)) (node (node (lf 12282224791) (lf 9150485859658302554128) (lf 12282224791) (lf 12282224791)) (node (lf 117111747322053) (lf 136353669906516) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835915977) (lf 1044917583902081046) (lf 136904835915977) (lf 136904835915977)) (lf 3539297)) (node (node (lf 466981) (lf 7822338308443889827870) (lf 466981) (lf 466981)) (node (lf 100344237589254090412032012) (lf 85221681070094) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 112434528969722038816768052) (lf 114355115524166) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 1134986279256350736))) (node (node (node (lf 10134560903) (lf 900827140743299136) (lf 10134560903) (lf 10134560903)) (node (lf 99517816152213) (lf 7822284274044454305838) (lf 99517816152213) (lf 99517816152213)) (node (lf 761939) (lf 107762542116932) (lf 761939) (lf 761939)) (lf 14093884496544902398014)) (node (node (lf 1187857) (lf 1144052856904466556) (lf 1187857) (lf 1187857)) (node (lf 8389107765) (lf 138550679928886) (lf 8389107765) (lf 8389107765)) (node (lf 942187) (lf 1044909887320424456) (lf 942187) (lf 942187)) (lf 3424565)) (node (node (lf 1288081174635470862) (lf 9298275985030361579536) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 48933166964805) (lf 698134917183275016) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792478797) (lf 140748494667812) (lf 68726792478797) (lf 68726792478797)) (lf 3342703)) (node (node (lf 15772016811) (lf 9298275992726942973982) (lf 15772016811) (lf 15772016811)) (node (lf 130855844003982) (lf 747682760361295894) (lf 130855844003982) (lf 130855844003982)) (node (lf 134705544077493) (lf 140753058463832) (lf 134705544077493) (lf 134705544077493)) (lf 10940039198))) (node (node (node (lf 9597722763) (lf 918844280247222307) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 9371954891426951331886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056395) (lf 129752774836294) (lf 2056395) (lf 2056395)) (lf 141304224751809)) (node (node (lf 114908697043081) (lf 7822194185559232315408) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228309023) (lf 9298113881832055013440) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 1153049057083326472) (lf 1925283) (lf 1925283)) (lf 3293509)) (node (node (lf 1351843) (lf 8264925058224903012382) (lf 1351843) (lf 1351843)) (node (lf 48933703852041) (lf 137997836812296) (lf 48933703852041) (lf 48933703852041)) (node (lf 1135037413527748780) (lf 140748629147686) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3539325)) (node (node (lf 8707709974640019669132) (lf 9371756731943835041836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 137999715713060) (lf 123709085556937) (lf 123709085556937)) (lf 136905775538359) (lf 11544059948)))) (node (node (node (node (lf 1597575) (lf 13087653934) (lf 1597575) (lf 1597575)) (node (lf 4362461229) (lf 112161729380396) (lf 4362461229) (lf 4362461229)) (node (lf 1098999269653364932) (lf 137999850078246) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905775554793)) (node (node (lf 112711552835717) (lf 1008922877850550356) (lf 112711552835717) (lf 112711552835717)) (node (lf 516157) (lf 123157382692916) (lf 516157) (lf 516157)) (node (lf 1135030266232471756) (lf 138005219033176) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3547567)) (node (node (lf 14295408773) (lf 7822239221555506102288) (lf 14295408773) (lf 14295408773)) (node (lf 581699) (lf 9372062992111659581512) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 738672806958759958) (lf 7047274567) (lf 7047274567)) (lf 3211609)) (node (node (lf 1035927981061849222) (lf 9297978755151535980574) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980235) (lf 882790748511567884) (lf 13758980235) (lf 13758980235)) (node (lf 16309182643) (lf 107758045675588) (lf 16309182643) (lf 16309182643)) (lf 900799095143686160))) (node (node (node (lf 11074117765) (lf 864791188308672547) (lf 11074117765) (lf 11074117765)) (node (lf 16308953267) (lf 9372062976718496792620) (lf 16308953267) (lf 16308953267)) (node (lf 6510288981) (lf 129752774836280) (lf 6510288981) (lf 6510288981)) (lf 14020088513050675216444)) (node (node (lf 9731956871) (lf 16643981379) (lf 9731956871) (lf 9731956871)) (node (lf 1466523) (lf 7822338321638029361206) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348696) (lf 738665111585325064) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473693)) (node (node (lf 1237129) (lf 9150503874056812068880) (lf 1237129) (lf 1237129)) (node (lf 125907571875973) (lf 9372062998708729348180) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108541542600) (lf 9076861016248450646038) (lf 128108541542600) (lf 128108541542600)) (lf 3309923)) (node (node (lf 7046897701) (lf 9371864810638310735902) (lf 7046897701) (lf 7046897701)) (node (lf 130305886822541) (lf 1062934733740933134) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664576213) (lf 127550328864838) (lf 139104664576213) (lf 139104664576213)) (lf 1144021517400522768))) (node (node (node (lf 11208417415) (lf 954868679756505152) (lf 11208417415) (lf 11208417415)) (node (lf 846776247694688404) (lf 9371810776238875213870) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827037) (lf 1062957274601717828) (lf 1827037) (lf 1827037)) (lf 9445881521099734106334)) (node (node (lf 1140973577) (lf 7084261372214724771856) (lf 1140973577) (lf 1140973577)) (node (lf 12953559221) (lf 7822320312737077985344) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 7674728314962298044424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391803)) (node (node (lf 12819095695) (lf 7084324430306089467934) (lf 12819095695) (lf 12819095695)) (node (lf 57729796874311) (lf 738675560167014408) (lf 57729796874311) (lf 57729796874311)) (node (lf 13429720636300764741676) (lf 936838887815823396) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3228021)) (node (node (lf 59926403964941) (lf 7527055302971760164908) (lf 59926403964941) (lf 59926403964941)) (node (lf 1712209) (lf 85222218203158) (lf 1712209) (lf 1712209)) (node (lf 9298262528114529304756) (lf 1153056760107286632) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 1134993975838007326))) (node (node (node (lf 1155085) (lf 13423370312) (lf 1155085) (lf 1155085)) (node (lf 135801968320663) (lf 9372062977818008420398) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 17181139014) (lf 6510321749) (lf 6510321749)) (lf 1157564759124410560)) (node (node (lf 1543675923) (lf 9371720687753653223440) (lf 1543675923) (lf 1543675923)) (node (lf 8523341855) (lf 9298167925027583557696) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 738667308461096972) (lf 7047258181) (lf 7047258181)) (lf 3457353)) (node (node (lf 1351717) (lf 6715425577628246376478) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 1130533257969762312) (lf 128107132035269) (lf 128107132035269)) (node (lf 1648378493627318318) (lf 936856480001851448) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3441023)) (node (node (lf 3154468879) (lf 8264961094718503436332) (lf 3154468879) (lf 3154468879)) (node (lf 696403) (lf 1130531060825522212) (lf 696403) (lf 696403)) (lf 140204310421687) (lf 1116999921515298860))))) (node (node (node (node (node (lf 548875) (lf 810743594935025710) (lf 548875) (lf 548875)) (node (lf 61026049810447) (lf 7527136367765052981292) (lf 61026049810447) (lf 61026049810447)) (node (lf 1744981) (lf 1130537657895387172) (lf 1744981) (lf 1744981)) (lf 1117028513516142774)) (node (node (lf 5167521805) (lf 954875276826345539) (lf 5167521805) (lf 5167521805)) (node (lf 1107989974220062870) (lf 7379562419573154644020) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8389369941) (lf 1044949473161969744) (lf 8389369941) (lf 8389369941)) (lf 3162371)) (node (node (lf 7748434236364146507923) (lf 9150368766067990708240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819292319) (lf 9298276011418640646208) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 936825694213242892) (lf 16443580645) (lf 16443580645)) (lf 3178833)) (node (node (lf 125906229502117) (lf 98966650126366) (lf 125906229502117) (lf 125906229502117)) (node (lf 114362699776136) (lf 1130538755527983112) (lf 114362699776136) (lf 114362699776136)) (node (lf 140203773452463) (lf 17180442680) (lf 140203773452463) (lf 140203773452463)) (lf 774708755769425936))) (node (node (node (lf 1089541) (lf 878307492533633076) (lf 1089541) (lf 1089541)) (node (lf 532525) (lf 9150539918246993887276) (lf 532525) (lf 532525)) (node (lf 1098999269653250196) (lf 140754334040102) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 136905708437736)) (node (node (lf 918828891648401540) (lf 1117009268907638868) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11585104751533025017898) (lf 139650057355316) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1040479) (lf 1130533264412213352) (lf 1040479) (lf 1040479)) (lf 3178765)) (node (node (lf 30238650327059) (lf 7527136352371890192400) (lf 30238650327059) (lf 30238650327059)) (node (lf 1728707) (lf 136353133035596) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 82469278122006) (lf 16577798375) (lf 16577798375)) (lf 3490139)) (node (node (lf 7046750245) (lf 105563719991326) (lf 7046750245) (lf 7046750245)) (node (lf 44535388921869) (lf 1044920335097200652) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727597867093) (lf 9076734940747651481668) (lf 68727597867093) (lf 68727597867093)) (lf 954842291477438480))) (node (node (node (lf 1105927) (lf 12214362166) (lf 1105927) (lf 1105927)) (node (lf 64324987412501) (lf 7527091332868290822190) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901705) (lf 135250333057080) (lf 8120901705) (lf 8120901705)) (lf 139104664527069)) (node (node (lf 10671480971) (lf 17046683683) (lf 10671480971) (lf 10671480971)) (node (lf 9224227824150015983770) (lf 9298113876334496874550) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17248821471) (lf 747672310840082440) (lf 17248821471) (lf 17248821471)) (lf 3440927)) (node (node (lf 1269899) (lf 9298113855443775946768) (lf 1269899) (lf 1269899)) (node (lf 7822338331541218279556) (lf 9298276029010826690656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315742795) (lf 1153012775078117412) (lf 7315742795) (lf 7315742795)) (lf 3244397)) (node (node (lf 1400875) (lf 123155906297886) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1130511268542185492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104933028021) (lf 140753863868486) (lf 139104933028021) (lf 139104933028021)) (lf 900806791725080606))) (node (node (node (lf 9731907717) (lf 12885450816) (lf 9731907717) (lf 9731907717)) (node (lf 1098981675319459988) (lf 9371864819434403758126) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827027) (lf 114359611818054) (lf 1827027) (lf 1827027)) (lf 141304359002361)) (node (node (lf 5435957257) (lf 9150296708473952649232) (lf 5435957257) (lf 5435957257)) (node (lf 16980091053) (lf 7822338327135587500096) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 1044909887320539144) (lf 1876131) (lf 1876131)) (lf 3408193)) (node (node (lf 1581201) (lf 94568603549726) (lf 1581201) (lf 1581201)) (node (lf 48933703852101) (lf 137997836550152) (lf 48933703852101) (lf 48933703852101)) (node (lf 139104127590573) (lf 1107975676206186532) (lf 139104127590573) (lf 139104127590573)) (lf 3187075)) (node (node (lf 130303739125925) (lf 7084360466799689891884) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513254010118275088) (lf 140754333909014) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 8121147447) (lf 878300894926897196)))) (node (node (node (node (lf 1138821) (lf 900827139535339566) (lf 1138821) (lf 1138821)) (node (lf 855780147877691534) (lf 9150449846254446313516) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610133) (lf 882796796832153638) (lf 64327403610133) (lf 64327403610133)) (lf 66528440393817)) (node (node (lf 81000834017446539126980612) (lf 13690830915) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362543159) (lf 105565196386356) (lf 4362543159) (lf 4362543159)) (node (lf 1024093) (lf 127553751547992) (lf 1024093) (lf 1024093)) (lf 3227907)) (node (node (lf 3556941829) (lf 7527082309176361648144) (lf 3556941829) (lf 3556941829)) (node (lf 17114325151) (lf 116561655005256) (lf 17114325151) (lf 17114325151)) (node (lf 15906676933) (lf 1153012773601722382) (lf 15906676933) (lf 15906676933)) (lf 3424597)) (node (node (lf 8412526040113556504708) (lf 7084369466302363254814) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249731208) (lf 698139315498287116) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1990771) (lf 17180590136) (lf 1990771) (lf 1990771)) (lf 810727102260609040))) (node (node (node (lf 1409392645) (lf 1008913530995081268) (lf 1409392645) (lf 1409392645)) (node (lf 1466419) (lf 9150593961442522431532) (lf 1466419) (lf 1466419)) (node (lf 5973270551) (lf 16844898360) (lf 5973270551) (lf 5973270551)) (lf 1040507)) (node (node (lf 25840603766799) (lf 15033172003) (lf 25840603766799) (lf 25840603766799)) (node (lf 1548443) (lf 8265006136212335362102) (lf 1548443) (lf 1548443)) (node (lf 17114603743) (lf 140754334580840) (lf 17114603743) (lf 17114603743)) (lf 3178773)) (node (node (lf 10671546515) (lf 9298023783451228373008) (lf 10671546515) (lf 10671546515)) (node (lf 97926681079912863791333380) (lf 9372062994310682837068) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 1044917583901933590) (lf 16577781927) (lf 16577781927)) (lf 3408225)) (node (node (lf 3825524745) (lf 8265042151815214858270) (lf 3825524745) (lf 3825524745)) (node (lf 44535388872717) (lf 1098963530625744908) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727329169461) (lf 1153049061109858372) (lf 68727329169461) (lf 68727329169461)) (lf 9664225296))) (node (node (node (lf 4764852231) (lf 1135014320695902262) (lf 4764852231) (lf 4764852231)) (node (lf 64324987297813) (lf 9297978763947629002798) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526963769417) (lf 138001863196740) (lf 66526963769417) (lf 66526963769417)) (lf 9445872513899808129212)) (node (node (lf 11745222791) (lf 1135043453861691459) (lf 11745222791) (lf 11745222791)) (node (lf 532541) (lf 9298167919530025418806) (lf 532541) (lf 532541)) (node (lf 1153045214564942032) (lf 882780298319167496) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3309867)) (node (node (lf 1302559) (lf 136349106503696) (lf 1302559) (lf 1302559)) (node (lf 12027736542807803314182) (lf 139654620758136) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726059) (lf 1044925280483213348) (lf 15906726059) (lf 15906726059)) (lf 3244399)) (node (node (lf 11611234443) (lf 136350046027806) (lf 11611234443) (lf 11611234443)) (node (lf 16040845455) (lf 1130537656821645332) (lf 16040845455) (lf 16040845455)) (node (lf 139104664461525) (lf 140751447720016) (lf 139104664461525) (lf 139104664461525)) (lf 954849988058832926))) (node (node (node (lf 1006739467) (lf 1135012667535679552) (lf 1006739467) (lf 1006739467)) (node (lf 65424633258007) (lf 123156980039726) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728715) (lf 16845045830) (lf 1728715) (lf 1728715)) (lf 141304358969537)) (node (node (lf 114908697059465) (lf 7084324422609508073488) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362592287) (lf 9371864829330008408128) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 1044909887320686600) (lf 1892515) (lf 1892515)) (lf 3178821)) (node (node (lf 303139) (lf 6715398556030482104350) (lf 303139) (lf 303139)) (node (lf 48933166948361) (lf 137997836664840) (lf 48933166948361) (lf 48933166948361)) (node (lf 1135037413930598572) (lf 1062940778772758566) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3416479)) (node (node (lf 1062952877763674276) (lf 98967589650476) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027432081) (lf 882795697320525860) (lf 14027432081) (lf 14027432081)) (lf 8523800631) (lf 918828887084204067)))) (node (node (node (node (lf 1138823) (lf 11677319203) (lf 1138823) (lf 1138823)) (node (lf 1071961176664227982) (lf 109962706092076) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 936839992360697894) (lf 134704470319301) (lf 134704470319301)) (lf 66528305946681)) (node (node (lf 95117487743109) (lf 1135019264605519939) (lf 95117487743109) (lf 95117487743109)) (node (lf 66524816023605) (lf 109963242962996) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832804045) (lf 138004682096728) (lf 14832804045) (lf 14832804045)) (lf 3416479)) (node (node (lf 12147925139) (lf 9371756716550672252944) (lf 12147925139) (lf 12147925139)) (node (lf 17248559293) (lf 138551887888456) (lf 17248559293) (lf 17248559293)) (node (lf 15369543845) (lf 9076870019049658892302) (lf 15369543845) (lf 15369543845)) (lf 3424599)) (node (node (lf 127005338427527) (lf 8264961087021922041886) (lf 127005338427527) (lf 127005338427527)) (node (lf 12175328511995280900106) (lf 747682759690207244) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16443662515) (lf 140753461166136) (lf 16443662515) (lf 16443662515)) (lf 819734301515366416))) (node (node (node (lf 11074084997) (lf 1135006070465912884) (lf 11074084997) (lf 11074084997)) (node (lf 12148170899) (lf 138550008840236) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856315781190) (lf 16845045816) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 2056427)) (node (node (lf 96216999387275) (lf 1117015865977405536) (lf 96216999387275) (lf 96216999387275)) (node (lf 1564827) (lf 9371810780636921724982) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 1153003977105915912) (lf 1843297) (lf 1843297)) (lf 3375389)) (node (node (lf 12282159239) (lf 9298059812248247402512) (lf 12282159239) (lf 12282159239)) (node (lf 125907840344261) (lf 138552693194836) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835899593) (lf 140747555405846) (lf 136904835899593) (lf 136904835899593)) (lf 3162467)) (node (node (lf 303113) (lf 112160789856286) (lf 303113) (lf 303113)) (node (lf 130306155323589) (lf 85221681184782) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104933028083) (lf 1044949469739221062) (lf 139104933028083) (lf 139104933028083)) (lf 1134986279256612880))) (node (node (node (lf 11208302727) (lf 918839882200670272) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573477) (lf 8265006131814288850990) (lf 134702322573477) (lf 134702322573477)) (node (lf 778323) (lf 138001863344196) (lf 778323) (lf 778323)) (lf 14093884496544365527102)) (node (node (lf 9346855575561) (lf 6346391609265000529936) (lf 9346855575561) (lf 9346855575561)) (node (lf 499757) (lf 139650191573046) (lf 499757) (lf 499757)) (node (lf 876611) (lf 1062924286098341896) (lf 876611) (lf 876611)) (lf 3359031)) (node (node (lf 10551960982613777367054) (lf 9372062961325334003728) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729259987013) (lf 698136016694919176) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792429645) (lf 882795691616272420) (lf 68726792429645) (lf 68726792429645)) (lf 3482023)) (node (node (lf 1417261) (lf 9372062969021915398174) (lf 1417261) (lf 1417261)) (node (lf 1071978771065159822) (lf 1130494776001740822) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9298276040563618513108) (lf 1108015258624950360) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 10603749406))) (node (node (node (lf 13624254603) (lf 918844288233209928) (lf 13624254603) (lf 13624254603)) (node (lf 135801968418983) (lf 136351119769646) (lf 135801968418983) (lf 135801968418983)) (node (lf 1663131) (lf 138004547862598) (lf 1663131) (lf 1663131)) (lf 141304224555201)) (node (node (lf 14026940557) (lf 94567664025616) (lf 14026940557) (lf 14026940557)) (node (lf 8523341879) (lf 9371900858127027437632) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 9076861008551869251592) (lf 1990851) (lf 1990851)) (lf 3162439)) (node (node (lf 1368227) (lf 95668115193886) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 1044920334828765192) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 1153049059096592422) (lf 1957999) (lf 1957999)) (lf 3359103)) (node (node (lf 1062952877763625100) (lf 7084369473998944649260) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724066449) (lf 90170356072484) (lf 114912724066449) (lf 114912724066449)) (lf 140204444672231) (lf 11543273516)))) (node (node (node (node (lf 1204363) (lf 1116988373153112110) (lf 1204363) (lf 1204363)) (node (lf 3154485265) (lf 9150503889449974857772) (lf 3154485265) (lf 3154485265)) (node (lf 990909030104334484) (lf 1044926383417786406) (lf 990909030104334484) (lf 990909030104334484)) (lf 141303956300009)) (node (node (lf 774698310208405636) (lf 14227767331) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 499763) (lf 9150593965840568942644) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 17181139032) (lf 1826911) (lf 1826911)) (lf 3383707)) (node (node (lf 14295670933) (lf 100065222246416) (lf 14295670933) (lf 14295670933)) (node (lf 614467) (lf 116561923440716) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 7674584207470803320854) (lf 7986864231) (lf 7986864231)) (lf 3293529)) (node (node (lf 8486322024707295297670) (lf 9371765731446508404766) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1925323) (lf 1130511268005314572) (lf 1925323) (lf 1925323)) (node (lf 9224480056519836713138) (lf 1044942872669372484) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 900827137522073616))) (node (node (node (lf 13221601413) (lf 864791188510081078) (lf 13221601413) (lf 13221601413)) (node (lf 8929043885775664726162) (lf 9372080991117006307372) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973385289) (lf 138004547862584) (lf 5973385289) (lf 5973385289)) (lf 14020088513050138345532)) (node (node (lf 96217938927759) (lf 16644595832) (lf 96217938927759) (lf 96217938927759)) (node (lf 2056371) (lf 112162400469046) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 8707601867903835865096) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490077)) (node (node (lf 1220745) (lf 9298077826646756917264) (lf 1220745) (lf 1220745)) (node (lf 125908377247941) (lf 9372081013107238862932) (lf 125908377247941) (lf 125908377247941)) (node (lf 136355080093896) (lf 1153051257046138902) (lf 136355080093896) (lf 136355080093896)) (lf 3178857)) (node (node (lf 466953) (lf 116558836432926) (lf 466953) (lf 466953)) (node (lf 8707854109071898132676) (lf 140747891392526) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104664576181) (lf 17180590150) (lf 139104664576181) (lf 139104664576181)) (lf 878296495940796446))) (node (node (node (lf 747680011046158471) (lf 1008911876090232867) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1098981675319574692) (lf 109962840309806) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810643) (lf 1130533261996294212) (lf 1810643) (lf 1810643)) (lf 9445881521099734106302)) (node (node (lf 5435957263) (lf 7379409277394614468624) (lf 5435957263) (lf 5435957263)) (node (lf 12953559213) (lf 109964048269376) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 882780299661443080) (lf 1892581) (lf 1892581)) (lf 3506491)) (node (node (lf 8191210140077751713934) (lf 7379472335485979164702) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120453641) (lf 1130493675550572552) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127639757) (lf 90165859631140) (lf 139104127639757) (lf 139104127639757)) (lf 3277173)) (node (node (lf 3020201997) (lf 8264925065921484406828) (lf 3020201997) (lf 3020201997)) (node (lf 53331750395977) (lf 137998776336406) (lf 53331750395977) (lf 53331750395977)) (lf 9298276040562678857908) (lf 1135014319085289502))) (node (node (node (lf 1140957195) (lf 1135017065582231619) (lf 1140957195) (lf 1140957195)) (node (lf 855784546461073558) (lf 9372080992216517935150) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321741) (lf 17180876870) (lf 6510321741) (lf 6510321741)) (lf 9482770506747171569856)) (node (node (lf 3422724115) (lf 6715398548333900709904) (lf 3422724115) (lf 3422724115)) (node (lf 12953575607) (lf 9371954901322555981888) (lf 12953575607) (lf 12953575607)) (node (lf 7852630117) (lf 1153011673955860492) (lf 7852630117) (lf 7852630117)) (lf 3162443)) (node (node (lf 3557138469) (lf 7084360459103108497438) (lf 3557138469) (lf 3557138469)) (node (lf 114912455598217) (lf 1071941932593037320) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718443) (lf 107758045659192) (lf 17114718443) (lf 17114718443)) (lf 3506559)) (node (node (lf 3154436111) (lf 100067101294636) (lf 3154436111) (lf 3154436111)) (node (lf 16309199059) (lf 1062939682415673380) (lf 16309199059) (lf 16309199059)) (lf 140204310323383) (lf 1135001672419213347))))) (node (node (node (node (node (lf 548883) (lf 878300895061114926) (lf 548883) (lf 548883)) (node (lf 96218744414351) (lf 7822284272944942678060) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 140754334023716) (lf 64327135158293) (lf 64327135158293)) (lf 1144050661371723958)) (node (node (lf 3020005381) (lf 954875284275494988) (lf 3020005381) (lf 3020005381)) (node (lf 35737953558581) (lf 7527136372163099492404) (lf 35737953558581) (lf 35737953558581)) (node (lf 761941) (lf 1130531063778312272) (lf 761941) (lf 761941)) (lf 3187075)) (node (node (lf 1220629) (lf 9297942718657935556624) (lf 1220629) (lf 1220629)) (node (lf 17114325175) (lf 9372062987713613070400) (lf 17114325175) (lf 17114325175)) (node (lf 15638241477) (lf 1153035863212032012) (lf 15638241477) (lf 15638241477)) (lf 3211601)) (node (node (lf 1026919682631049378) (lf 9150395795362336374814) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1044949476249731208) (lf 140747891343368) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040911023) (lf 114355115524152) (lf 16040911023) (lf 16040911023)) (lf 783715955024183312))) (node (node (node (lf 872488965) (lf 918833285130903604) (lf 872488965) (lf 872488965)) (node (lf 368657) (lf 9298113870836938735660) (lf 368657) (lf 368657)) (node (lf 7986683987) (lf 107762541953080) (lf 7986683987) (lf 7986683987)) (lf 140754200477928)) (node (node (lf 1171471) (lf 1135023662652096579) (lf 1171471) (lf 1171471)) (node (lf 1564861) (lf 9372080995515052818484) (lf 1564861) (lf 1564861)) (node (lf 778271) (lf 1071984265065775208) (lf 778271) (lf 778271)) (lf 3244301)) (node (node (lf 2080563219) (lf 7822284257551779889168) (lf 2080563219) (lf 2080563219)) (node (lf 1613893) (lf 138552156323916) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 1107967979624529942) (lf 15638257831) (lf 15638257831)) (lf 3539291)) (node (node (lf 466983) (lf 9150449838557864919070) (lf 466983) (lf 466983)) (node (lf 59928551710789) (lf 1130531059214909452) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727597867061) (lf 1153035866970128452) (lf 68727597867061) (lf 68727597867061)) (lf 954870333050617872))) (node (node (node (lf 2617319431) (lf 13087719478) (lf 2617319431) (lf 2617319431)) (node (lf 31339638464533) (lf 7822239238048180518958) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287332425) (lf 138005219033144) (lf 53332287332425) (lf 53332287332425)) (lf 9445872513900345131228)) (node (node (lf 11745222795) (lf 17046986878) (lf 11745222795) (lf 11745222795)) (node (lf 1548349) (lf 9371900852629469298742) (lf 1548349) (lf 1548349)) (node (lf 15101305041) (lf 8560036922513145774088) (lf 15101305041) (lf 15101305041)) (lf 3490079)) (node (node (lf 156136825323532) (lf 9371900831738748370960) (lf 156136825323532) (lf 156136825323532)) (node (lf 8412634141899923931268) (lf 9372063005305799114848) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742763) (lf 882795691481956388) (lf 7315742763) (lf 7315742763)) (lf 3309933)) (node (node (lf 3154485291) (lf 9150593953745941037086) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898083468) (lf 85222083837972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905641205973) (lf 140753998102598) (lf 136905641205973) (lf 136905641205973)) (lf 900827138461597726))) (node (node (node (lf 110510650499205) (lf 13087801408) (lf 110510650499205) (lf 110510650499205)) (node (lf 1499191) (lf 116559910174766) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 138002668585030) (lf 1827019) (lf 1827019)) (lf 141304359002337)) (node (node (lf 79724190736521) (lf 9297870661063897497616) (lf 79724190736521) (lf 79724190736521)) (node (lf 1135012671898681516) (lf 112163071557696) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925351) (lf 140746615734280) (lf 1925351) (lf 1925351)) (lf 3506497)) (node (node (lf 1843345) (lf 9150359766565317345310) (lf 1843345) (lf 1843345)) (node (lf 57729796874309) (lf 882790748243132424) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307497500845) (lf 140748494929956) (lf 130307497500845) (lf 130307497500845)) (lf 3219847)) (node (node (lf 130304812884133) (lf 7379508371979579588652) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513262256791027728) (lf 747687708499165220) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 8523800691) (lf 819749693805658147)))) (node (node (node (node (lf 1204357) (lf 918829986596020270) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260774) (lf 9298023798844391161900) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 1130511269750145062) (lf 64327135043605) (lf 64327135043605)) (lf 66528440393785)) (node (node (lf 95117487743115) (lf 13691805772) (lf 95117487743115) (lf 95117487743115)) (node (lf 66524816023607) (lf 9150449850652492824628) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101305045) (lf 138004279394392) (lf 15101305045) (lf 15101305045)) (lf 3260675)) (node (node (lf 5704425477) (lf 98965710602256) (lf 5704425477) (lf 5704425477)) (node (lf 1581121) (lf 123158724870216) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 140747018272782) (lf 15906676901) (lf 15906676901)) (lf 3539285)) (node (node (lf 1368103) (lf 7379517371482252951582) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 698140415009931276) (lf 1663051) (lf 1663051)) (node (lf 7986913395) (lf 140753058463800) (lf 7986913395) (lf 7986913395)) (lf 878300893047848976))) (node (node (node (lf 4630618117) (lf 12080144436) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 9298167914032467279916) (lf 3691421747) (lf 3691421747)) (node (lf 7986683927) (lf 114359611818040) (lf 7986683927) (lf 7986683927)) (lf 2072827)) (node (node (lf 25840603750411) (lf 15033720928) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056381) (lf 105565330604086) (lf 2056381) (lf 2056381)) (node (lf 2089183) (lf 1108015261108060268) (lf 2089183) (lf 2089183)) (lf 3195157)) (node (node (lf 12282159251) (lf 9371810759746200797200) (lf 12282159251) (lf 12282159251)) (node (lf 97926681115941660810297348) (lf 9372081008709192351820) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121032777) (lf 140747555258390) (lf 8121032777) (lf 8121032777)) (lf 3490145)) (node (node (lf 7046897703) (lf 109961766567966) (lf 7046897703) (lf 7046897703)) (node (lf 59928820162573) (lf 140747891376140) (lf 59928820162573) (lf 59928820162573)) (node (lf 112434676557187077582389332) (lf 1153051260133146692) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 13087408144))) (node (node (node (lf 4765048839) (lf 1144014369366499382) (lf 4765048839) (lf 4765048839)) (node (lf 93089501971846011145191444) (lf 9371765740242601426990) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12691900407449987481672) (lf 936856485035114564) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 9335178535360133824700)) (node (node (lf 11745353871) (lf 1144050653250650179) (lf 11745353871) (lf 11745353871)) (node (lf 8389140541) (lf 9371954895824997842998) (lf 8389140541) (lf 8389140541)) (node (lf 827459) (lf 74771488768008) (lf 827459) (lf 827459)) (lf 3277107)) (node (node (lf 1288081172555022350) (lf 138548129792016) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1646665) (lf 139654889193596) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 1062939679261130788) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3285391)) (node (node (lf 15772000427) (lf 138549069316126) (lf 15772000427) (lf 15772000427)) (node (lf 130856783577290) (lf 738675561106538518) (lf 130856783577290) (lf 130856783577290)) (node (lf 139104664461493) (lf 1153051260938453072) (lf 139104664461493) (lf 139104664461493)) (lf 1008913529518686238))) (node (node (node (lf 2885787659) (lf 1144019866924613667) (lf 2885787659) (lf 2885787659)) (node (lf 93694038668630720082395158) (lf 9150593962542034059310) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056403) (lf 127553751547974) (lf 2056403) (lf 2056403)) (lf 141304358772929)) (node (node (lf 14026940559) (lf 7379472327789397770256) (lf 14026940559) (lf 14026940559)) (node (lf 8523358271) (lf 116561118134336) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 1107960283043397640) (lf 1990891) (lf 1990891)) (lf 3195205)) (node (node (lf 352291) (lf 7084333437505344225310) (lf 352291) (lf 352291)) (node (lf 57729259970569) (lf 936833943771676680) (lf 57729259970569) (lf 57729259970569)) (node (lf 1067481769849749676) (lf 140748628885542) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3441021)) (node (node (lf 1062944631225090188) (lf 9150395803058917769260) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206729) (lf 1130511269615927332) (lf 15101206729) (lf 15101206729)) (lf 113039213253971786519593014) (lf 918828887084392492)))) (node (node (node (node (lf 1204359) (lf 11678277678) (lf 1204359) (lf 1204359)) (node (lf 8781505959233624260750) (lf 9150485875051465343020) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206597) (lf 1130517866820010022) (lf 134705007206597) (lf 134705007206597)) (lf 66527500640313)) (node (node (lf 112709673787525) (lf 1135019269370642508) (lf 112709673787525) (lf 112709673787525)) (node (lf 8120639541) (lf 112162266251316) (lf 8120639541) (lf 8120639541)) (node (lf 16980353237) (lf 134148673929304) (lf 16980353237) (lf 16980353237)) (lf 3449251)) (node (node (lf 14295408787) (lf 7084369458605781860368) (lf 14295408787) (lf 14295408787)) (node (lf 140750441922748) (lf 139651399532616) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892455) (lf 1153052356020912142) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 1035927981531652258) (lf 100066161770526) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1679563) (lf 1130494775330652172) (lf 1679563) (lf 1679563)) (node (lf 16577880275) (lf 140753863868472) (lf 16577880275) (lf 16577880275)) (lf 878301992559493136))) (node (node (node (lf 13221568645) (lf 1144013269854871604) (lf 13221568645) (lf 13221568645)) (node (lf 16308936883) (lf 139649520484396) (lf 16308936883) (lf 16308936883)) (node (lf 12617996333166321254422) (lf 127553751547960) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 2072701)) (node (node (lf 9731956875) (lf 1135030264486920288) (lf 9731956875) (lf 9731956875)) (node (lf 2056383) (lf 109963377180726) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 738665109437841416) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391773)) (node (node (lf 819742003734659206) (lf 7822338300747308433424) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 112713432342661) (lf 139652204838996) (lf 112713432342661) (lf 112713432342661)) (node (lf 1117020816129425608) (lf 9076843001849941131286) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3228003)) (node (node (lf 860197) (lf 9150503881753393463326) (lf 860197) (lf 860197)) (node (lf 114912724033677) (lf 85221681332238) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905641320661) (lf 1062963868517138502) (lf 136905641320661) (lf 136905641320661)) (lf 1135014318145765392))) (node (node (node (lf 10134610055) (lf 918841539252813888) (lf 10134610055) (lf 10134610055)) (node (lf 134702859460773) (lf 105564793733166) (lf 134702859460773) (lf 134702859460773)) (node (lf 778315) (lf 1044942876092203076) (lf 778315) (lf 778315)) (lf 115457101795695841518534718)) (node (node (lf 1140973581) (lf 6641539514444890226704) (lf 1140973581) (lf 1140973581)) (node (lf 8389107757) (lf 9298276005921082507318) (lf 8389107757) (lf 8389107757)) (node (lf 942147) (lf 140746615619592) (lf 942147) (lf 942147)) (lf 3424567)) (node (node (lf 10671546511) (lf 9372080975723843518480) (lf 10671546511) (lf 10671546511)) (node (lf 40136939708425) (lf 698139315229851656) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792429613) (lf 882795692824231972) (lf 68726792429613) (lf 68726792429613)) (lf 3178869)) (node (node (lf 3020251149) (lf 9372080983420424912926) (lf 3020251149) (lf 3020251149)) (node (lf 130856783577230) (lf 85222217941014) (lf 130856783577230) (lf 130856783577230)) (node (lf 9298276040563618513076) (lf 140753863868504) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 13087522846))) (node (node (node (lf 11476787339) (lf 954873085252239432) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418967) (lf 138550143057966) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956932425629850) (lf 138004682096710) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141303956119745)) (node (node (lf 14026940553) (lf 9150359758868735950864) (lf 14026940553) (lf 14026940553)) (node (lf 4228243487) (lf 123158187999296) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 1153003977374351372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227975)) (node (node (lf 1400995) (lf 9297942726354516951070) (lf 1400995) (lf 1400995)) (node (lf 57730333745161) (lf 1130531058946473992) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324271) (lf 1153052357631524902) (lf 69826438324271) (lf 69826438324271)) (lf 3383707)) (node (node (lf 1433647) (lf 7527091331768779194412) (lf 1433647) (lf 1433647)) (node (lf 1008921229187940496) (lf 137999715860516) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 140204444672183) (lf 13087637548)))) (node (node (node (node (lf 1335435) (lf 1135002771931029550) (lf 1335435) (lf 1335435)) (node (lf 532527) (lf 9298077842039919706156) (lf 532527) (lf 532527)) (node (lf 1098999269653364884) (lf 1130531060959739942) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141303956283625)) (node (node (lf 918813498284261508) (lf 14227767363) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1007677) (lf 9298167918430513791028) (lf 1007677) (lf 1007677)) (node (lf 794719) (lf 17180876888) (lf 794719) (lf 794719)) (lf 3178761)) (node (node (lf 117110136283269) (lf 9150404794865009737744) (lf 117110136283269) (lf 117110136283269)) (node (lf 680003) (lf 9298113888429124780108) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 738672808166719510) (lf 7449927751) (lf 7449927751)) (lf 3359067)) (node (node (lf 319525) (lf 7527136360068471586846) (lf 319525) (lf 319525)) (node (lf 1663115) (lf 85221546967052) (lf 1663115) (lf 1663115)) (node (lf 2007157) (lf 140750642266180) (lf 2007157) (lf 2007157)) (lf 918813493921341456))) (node (node (node (lf 11074183301) (lf 918834384642531382) (lf 11074183301) (lf 11074183301)) (node (lf 1482805) (lf 7084360467899201519662) (lf 1482805) (lf 1482805)) (node (lf 8120901717) (lf 130852286480440) (lf 8120901717) (lf 8120901717)) (lf 114852565098911132447113276)) (node (node (lf 10671497359) (lf 16912769148) (lf 10671497359) (lf 10671497359)) (node (lf 1400987) (lf 9371864823832450269238) (lf 1400987) (lf 1400987)) (node (lf 1585320401457315920) (lf 1153011673687425032) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522845)) (node (node (lf 10067542152) (lf 9371864802941729341456) (lf 10067542152) (lf 10067542152)) (node (lf 117111747289221) (lf 136354475212896) (lf 117111747289221) (lf 117111747289221)) (node (lf 136355080077512) (lf 747687701855387684) (lf 136355080077512) (lf 136355080077512)) (lf 3309929)) (node (node (lf 860217) (lf 9150539910550412492830) (lf 860217) (lf 860217)) (node (lf 8117504253868195217548) (lf 1130493676355878932) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 134706483601589) (lf 1108013059601662022) (lf 134706483601589) (lf 134706483601589)) (lf 783713199668355102))) (node (node (node (lf 4899086345) (lf 1008913531800387648) (lf 4899086345) (lf 4899086345)) (node (lf 1098981675319574676) (lf 7822338317239982850094) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810635) (lf 1130537660042870852) (lf 1810635) (lf 1810635)) (lf 9445881521099733975230)) (node (node (lf 1140957193) (lf 7526983229984559317008) (lf 1140957193) (lf 1140957193)) (node (lf 16980123837) (lf 9150485886046581620800) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 1153029265873731592) (lf 1925349) (lf 1925349)) (lf 3522875)) (node (node (lf 1302673) (lf 7527046288075924013086) (lf 1302673) (lf 1302673)) (node (lf 57730333745223) (lf 747682759421771784) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127639725) (lf 1107975676206039076) (lf 139104127639725) (lf 139104127639725)) (lf 3211639)) (node (node (lf 7315234853) (lf 95669054717996) (lf 7315234853) (lf 7315234853)) (node (lf 44535388905489) (lf 1130531059885998102) (lf 44535388905489) (lf 44535388905489)) (lf 2023543) (lf 1144021518340046878))) (node (node (node (lf 3020005387) (lf 1135017070347386952) (lf 3020005387) (lf 3020005387)) (node (lf 1107989974220161190) (lf 7084369478396991160372) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389402717) (lf 17181925446) (lf 8389402717) (lf 8389402717)) (lf 1157564759124213952)) (node (node (lf 12013723795) (lf 7527055287578597376016) (lf 12013723795) (lf 12013723795)) (node (lf 12953575599) (lf 136352327729216) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 140746884055052) (lf 7315693637) (lf 7315693637)) (lf 3244363)) (node (node (lf 3557072901) (lf 7527082316872943042590) (lf 3557072901) (lf 3557072901)) (node (lf 128106595131529) (lf 1130534357481406472) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773485231) (lf 140750642249784) (lf 140203773485231) (lf 140203773485231)) (lf 3539327)) (node (node (lf 7449468967) (lf 9150404810258172526636) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 1130533259848810532) (lf 14295916691) (lf 14295916691)) (lf 1144050661371822310) (lf 1135014320024813612))))))
set_option maxRecDepth 524288 in
private def p27813 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bee3aa86fa8da71d8c36946db8eda1b6a347c76d0d1d1bf63bb86fc8dab1ddc36a42318e9e08c21cac76107291c263b087088d9f1d9436746858eca1a1226dc73b09b51c7e39c84da8e031cdc26d44598e4e116237fc72308b11bf638f84588dbb1c9422c46db8e4211621cac6ff07291b3e37e83948d9b1c041ca42a58dba0a92347c6db054908c6367823083931b340e440098d1e0022346c68d00111a1634280088d231a44004418d82e60632290c6331d01013e02785208c9b18bc3264e5b8c62396a726c5271c9901de02c8076820b050c082459d8c66167232dc6310cb5197e318865e8cc318c4330419982ea06620cbc175032d062e0b9818a830f05cc0c3418982e606221a2c32106890d2e190834a8a9f18d42a7464b8c5e192a324c62f0c91191e3178646847b05e411e4403864a100a0aec14102b9193e317864e8e6b0b6439a434786420d1a1a1c321068538d602d8e349c9f12bc72740a58c620292379c3210de5380624c8e009d6f0edc1a34eb585720acc13f471b825a008a0fac6810b8619fa0f7c1ef055607d2197c32f0e36113a759c54b0ad50eee28683ba9beb0c0c6fa46bd8d7a0a9439886dc9d630e5c1e14eaf8a52152c27b4e3582ea09ec71a4ead872e0f3a735c4110e5a1c2e3b6870a820339ac23b81010805067602d817504f60672729c0c700451ba628d86e89c9f16247274767892a107a3a1c4a11ca5119e3b3874287af0e5c23b43d387a6119c1eb474d8ec21d32750c1e109fe0ec475346d98eee1b641524d5b895613326a4c5910bfd1bde37b8ea0884b140c74a4421884211742124d1d85ba07aa65ccd491a3a32e21a4c32106911bde05982650ded34766ad8d1c9d570ae41064d1d82763472359c7650d650eee190803d07753aa61cb83d49d4f150c2ad4ea589d613b401143bb87760d1a751c51f0af53a8628f834c9d3f149c29c4e9d8be213da74dc4af0cc509e6320867a84eb09d413c82c49d33140c29c419b82ea066a350c6a100c135260de8d488d47012435180609d2f00740514e958a9615ba73ac6b70d85358e0e982c48ddf39d437746f98e5a12e2351c6a30dc21be42904d5b9ab610b46b1473d89de162a374c34d1cde1cf2197c3190a02102419746a986421ba2142c0391d090a0e14182b1050915ce2ea82370ae509963b086a884c3099415482609d2718b425082fb0ca6389e6f381508bbb0c2c71345d9872e0f422b9c5dd09c217622b8c57309be15c20c6c51503193a46039809c9d1f0c0c13e4e8d89ba137c2c5460780e60342301c60309d2181a0cec52d03393a2e17f8e2a9d130c84247849106951b7e15286eb0dbd3a1e139877b0daf1d8c36b4e8580e6027a741c145013d3a061fe859c8eb31d9c3ac4e7f82ee07340114e7d803213da290c521069b0c6c1a6475d8e9e1d7273dc233058939e60ba852b09ed39de25583d09ceb1d9c35046f59cde1c1234fc6f50eca1a7a621c1cb04192f36621824717991c36208876f0ec61c32739c5891ce303441e8476b8a4614e234ac76b0d2a1cb425d432d86320cb2737c7650de939b62318475077d39ae3198e6a89f70c6427d8367065939ae2c984769cd3174432540a589660c3433040a1814200340524e67892a0ccc1df4e65860218c42f8866d0cbd398e2e685bb09ed398616b85590c79397e39787310dcd397631784970b86193a72dc3010cc11a5e21c86970d89396625d840d0291193624c864c9caf0e7431a84af0afa1984159854e8d1718bc325864d0b22142c27b468980121a2c3444e558c6217c432f84650b39394e25e86551ca31dd43954e4f8616198a726c5090a75392e183865c882f105420b8476840f12d40b5407780ee081c0684e4984760b12723c49507853916119827e8cc718c43314e4186423902721c32102e6010c0114e4186960fa41a44e3f892a11da357c7670d5d1d2e3b2874a8e2f0b6c0b546f38a2a010c1a346cb8e521bca349c6930d9501e60a280788d831c5c3604e3b82ea38ea71ec491072e0fac1df459584aa144c2ca85da9c77066c29383889c6338c43604e398aea084a34ec6c10d3a38de39584bc9c6b14b40cd4e3382ea0672718c7770e5538be08b811b004538b60678e2b8396084a714c4950839389e31884af0b121982712c49107e60efa711c6f10d4f1d8435346b18e9e1ac23a2c7610e893886317864c9c3f1d9c3774e1d8e561c463bb87109c371adc3964e199bda1cb238bc7770ed11c5639887168d2f1a5c38a4e1782c226ea70ac2dd1c051c6e37787670e351976318865c9c27169c169863a8a7f072c107453d8a7a137429f4e1183d60b140bd822d04a1383e34c87709c1b01ec2a88e029c170bec4c7411f823e0cfc2124e098eea1da26ffc2d11bfd381e15c82169c0b05dc0bc82c49c07072c0f84e018c5e0b942b4864e8e6b18ac39a4dff8c5612342d3863a9bfb37bc1884dfb8dca1ade3b686b68da31db43684df986460c9423b4df7820e167c20f4df5846637ce0e582e1058937c624681489bdf37b43724735891a18ea374c51106911a6e34d86e88d0f1a1c39a84da9bdb1db43b54deb8dc637a63bb86c09bcf1df4363c7310d8d1dd63bb87749bcb01ec0f84de385c207b26f0c7750eee1b8a34cc6990d79377e24082cd0291130625182ed02a112fe2608451097d37762a782bf08ed) (q (ReplayFast.packedGroup 6 0x78406088f089ff163462b84ff1d420ec41ab87470d960cb22c6c51f063607842a1852717d2309c28484ff1d420ec427b87410fda1634343474980862fa20b6cf8102da1d241938b7d97ce1d2e0d98b628e9305b45a98f8113b62df42a181f717da2d9a0b6cf81006e2df40b6869397ce06cc613416d93b63e0401a8f7508c611d4019854303ee0094235847102da2e4475087410e9615ec28f876282db06cc0b683b117310cc6207824d13d505b627f85430ab61d1c3a486cb0d260cc40b6811117812df65be81b3187d2fb675087410e963a8c5b54b7d96fa00d46004be797ce010c01b8b5a97cf2d9c01a8bec93b73e144ed8f8d17cd3e3e2518f5a97cf2d6c5f381c10332149c5fc4f8d93b63e145f381b5036e06642938b749f1711d423583d893b73e144ed8b91036e067c5d28f8917293dde0a281411eed276e23184751f0200dc1e282ad057e07c47c28f75006e276c7c38bec93b700dc0db819f13b60ec462b8f891819276e4ed822100ca23c27c4c52703313e162318475028a050c72183c51f0200d415682bf03e23e145a981a9172a066429381c117493e160f08f851f0f0ec450d4f8596ce06a460681990a4e070462b4f81855a0afc0f88f7f055a0afc0f88f75028605147c04f759f0a3dd45d44f8583ba07845fe4f83828a05041f680d09f031fdc7c04f7f828605147bf4f818fe6008a7bfc18902e6138c0114f7d85da0c427bdcf7b075e0eac5cd4f7b97420ec46274be797ce067c0da8b5e97cf2f9c0d48b5a9ef33de40db81ab17cd3de65fc819f18393dde07680d09eeb077c5c8463f892e0b8c31f4f738116052a7b8c941089225327b7c47f1bfa18f27b6c4a10c5a120436d4f6b86420c8c1de4f698b7a173c27b4f6789423bbc72884ba9ecb12047aa4eef85ea3bba7b1c4811eaa3d8670d84ba9ebf12047aa8f5d9c3612f27adc1531eb338c425d4f578eea37a417d8f1102a615d405383d89eab0b54041814a9ea7128425189aa8ae70e5c1e242158ae6096a108c215056608427a8ceb5041d3d162f08f449e9f37b477d4f4d88fe1baa7a5c2df1c41055625482fb0bda0552788c2fb095219521cfc39f00f11cf60838f108caf13a439e41558252195c6f381549c73029c71c4f498bee197a7a3c22f051609420c3c1870a26143c3274eef89423bba390c4890e413d161fd843f08713d0e3388f418b8a192a79fc39f016e01e279ec1911d1d3c5e2528f169e77167c39a4f3985de194a79bc7731df53cd616985ad0c753c7624982e5095a199c1838e210cbe19842af8f1c9e5b02547964f31839603042c48f309e67072c798c30b04253cbe39c82829e5b023c0114f2b8466097a794c5df02460a0a793c4a91de13c9620f846d07853c8e08e841e9e431b5c3624f1f8a220d1a78ec5290d153c6e3ba86549e330ffc082470f8d7e1c3a78bc5e10ca53c5616c848d0aa218f2789c64103d93c462cf825e9e1f01640114f0d8ee21b8425b4f0b813207c2784c443097d3c1e17d86531e0b379c0a94f038a5217fa780c07b0aa207c277fc2b303d93bf624285a50c753bee2d287349df3382431d4ef78dba1df277ac2ff04253bce2f686529de30bd4777c5e30ca53bb61d987030d753bae37589ec8e2b1c543be4ee98246177c1404ee78a12061a772c5091dc700d40c44ee18a0a148c30f85389dbf12b432f473980b21ce26c8c5151b213b7601c81209db706646fa819a9db300f41a24ed78a2a010c1a54d9180860d2220cc04108311c8e01e87228a6f141430f853699eb047412f43998732153a34fc23305010d3634f834c878f36441e381bd19e91a7e34f80608d4b1a940464ed58a26062a769c23306060a02768c2e11c053b3e04c83c09d9b14240c44dd584720a026e1c51503150f1e6ea83c71b853b2e01b837d00d53b2628a81889a7700dc1bf806a878f04ec2168d3a87830f0422f83c69297252c21d89429a43357c1cb845b079d1ce610587389a3f347c2168d209d8f16d427b4ec58e5612ea761c4bb0db61cb2760c23304b53afe11d85209d7b074c27b4ebb88ca11b41ea4d1b88d611d41e8470989620572378c7091a3513ee27d83ad0de1388e27f806d005e07840468e2306593ae62918e988de31bc41f24eb7872e0ef2740c307058914c63978d5a89f313e42984e698dfa1ad227dc02f09f5099613280b29cc300dc6b2c507068d34862198d649a3f347c2158d2080eb01d404f4e5980aa01aa709c5250c363522346c12912390996132868c9bbb107423683be9abf0e5c1df4709885a10bc6af46f18e121bc25f8c50d1d61106620c86a8931f263c14889b08eef148c29d476d896605723b2c39b00f11d8e5f88bf308ed1d86281853a8deb1b8c188451b9bd205421f3c51b069a1bd41f344fb875a13ea3aac6290b22189a3a7c50d068d1cee232846d07a11ce629581988e5f116c397473789561762398c6b100111cbe22f83d08e53120472c41019bf20402393c52d0bfd1c9631a8ddc8e470c8475b47218c56398231fc62f1cd1047e24a811e830318ac31f416d82da0602195c31906550cc618c83308caf18b432b46538c5a194a375c62b1c2518ee315863a8c7b18ac31e46558c5a1952364c6eb0d911afe37586be8dbb1cc436e46e18e621cba355c6e10d551b3639486cc8d231ca4348471d8e521c72381c7550e05) (ReplayFast.packedGroup 6 0xa4195803517f206cc61b40ef805e00a423a846b01dd0cae0178029004a11d415f846b056a140c1c0853b0a46149c10780ef9eee0f62033c73907a100be01788ef0e72346a030c0351efd013e0a18145064200dc01140338cca192a017c02f11de3de401282ad057e00bc0f580290a0600cc2128e6d06fe14ea017c47508d60f440178029009e2e540d38b98809f05140a18173006a008c071804981d61eba017cc15034e30ba014c067005e2dbc632802913b611d423583cf07a20124351873918290126033802f0d962dba017c0250e8e019c0248475057e050c156846b028a00bc1d0804f13b600a41e783d1084a07ac7218b570e7201841d68c4b0d463032030cb9f0d462e52014c143028a00a472180ee809f00bc1d0874700ce01240128475057e050c156846b028a2d4c1d68b671c8607ac030402f804a1d1c03380490a0611d40a1846b08c605141958b5316d60e1c5ad8e43077e2d9c017835111de152c2b583d1170e19045c08501065a1bb4737804f0e722d7a1c3c74b0657019c0d481bd08ea11ac1e783d10e723022030c425079d012623a814308c605145d28b75190a31bc01389db06ba0c6c024874900c207745fc81731c860efc1c38c5710e621d403f8023007e2f2c3508e1f0d12042c1954061974a2dd46428c6f13b61d24024835d004e11d40a18463028a06d45fc81731c860efc1c38c57142621d4011803f03062f2c549811100c21bbc1954749828605141d6874918ad23c62548f0680cf1d1c0338b75174a23c40a181450e92329c637851f16ea037c0138c5706ae01241a647499c861d22033c0250a06019c5c1852516f9019e03388f11f1503be013802b1735019e0a282ad057e019c0f580250a0623c415a814101de034410785271c9a0fbc29c816b062e18740de8bad185610ac622406791e2009403383e90a060afc15a8ba1041e2f06293853a974323c40338f831f1515c6481892909ff086c47a406789fe019c5d08be689ff00942b882ad056a05043208bc1179203bc18b84fe97cf06d40de8be897930094281856f09ce019c47882bf056a084c0d481bd033230225e0c0250a0615bc273853a9767069c5b14067804a140c5d985710ada139c0334bb397222e1c3208ba1855a0aec7738f7f007e097a5c8c74b16b523c601288f1171a140c5d08e94805300a40138b90971b1d1c5d78b7491e31d1c5c688f1175f06f461b48f1971a23c45d6c1bd186523c62918b8d004a152c15682bf03d6143c0b9846b056a118c5d68bb311e2197c5d78e4d07d215ac32585b50b8a13dc009818a91e311c4291814502860ab415f81eb1c86009428781730a96118c15d861f0836167427b8bc1175e0f2c72688f107e20fbc3d48bc788761e9a5e0c523004a0ab415f81eb0a1e152c33280670ad52ece291850f0a712ebe15f82b50b160f2c1064bad8a46009415682bf03d6143c29c8523004a152c15682bf03d6143c0a281431c8611d415a84630282187430d83170c9615ac29d8e2507ea05aa5d0c52300cd2e363a38025055a0afc0f58b750a46143c5c1c53916fa18745c34b7d96e22dac2158b8296af2d5c1ab836d18d12d5e625836118a5276e07280df174123c606d80df171523be23a846b079d1fb60db8b5a8e8f07040df8b628e83152c73c4693830607aa29bc3b5068d13fe1f7816a8663050c0a28ea480cf0fa429d403388ea11ac29183ce804b3e0415682bf03e211d42318025175200cc1e28c5b06622de401a8f7517fa13fc033853719120e040db8ca28a6f038c1d688f089ff31cc27f8bbb0a6e32241d68351142514de076869311de021450944ff98e6035c27f85370d270d4c648453781ee23ba27fc0a71a350cc6012816d837a30ea019c043006e2ff40da8b78804b3e0415682bf03e211d4231802509fe0cc40f0816d006e0f1401980670a6e2f9c3498c4f1ef6038c4784693870206dc62b453783c23e1a019c47108c600dc019841d08ea0f1401a833103c21a4c1d88a190e822f2429b8bc68e830ab415d87408d2700dc349416d855a0afc0f88f81004a13fc198816d07622df20b6c4ff004a3e0415682bf03e20cc40b68b6b16e207845be853788ea118c1938353078a284a0b6cf81004a13fc15682bf03e20cc429b847508c61d1c19383b1078a05b23a3cbe716ce0dec0db8b7482db0d3c7c0802509fe0ab415f81f1066214dc0f083cb16aa035c0b687468a6f078415682bf03e211d423185368e8f0ab415d8be716ce05ec0208b57067228643a0c11104b627a229bc3c316de0ebc50d433188ea118c5a98037006a00cc1e28f75172206dc5d283310a6e3dec5c68b9b08c611c45d1841d0816286229bc523070214dc5d74331971a2e445cd82ad08c60aec2388bad04c6108c19844ff89fe1c960de8b9889ff00947c084ff0e4a1d043a381c107962ee23a3c1c10e8e315c0218749836a2fe23a3c0df06ae05b23a0c1c118dd1c9623a8463078613fc0f082ad057e07c450d83af0382321227fc1b509fd1b2e3658c6506e631a2365c35d06c2320227fc4ff0b1b06f40d48c0889ff06f401280df0286051439c8be91c8639341a78bb3184e05b61d88e22804b05b40de8b99187e118c23a8f8108d611c439282bf056a276c107816d036a07040de8749078a084c012801100260ab40f880df09fe16341d88c4a8b1b))) (q (q (ReplayFast.packedGroup 6 0x328e257865e9923030c0114c8d846e1672644c25d04be00fc0c448af915e22cc27b4c85846e16e472a4c73861638b2637c39d0a9d319611a802298b70b846f98e05046e13da5ebc49506662f5c20d476385ae12343b18bce984317f46104c57841e30fc1094c53861618c42fe85fb1897381475e82c4988b08b415c8271031e085a61fc059033529561108a54987708dc1624c37815a054a270c4e109ba1812619c323079d165e2cb84f6985f0ccc1de4c2b89660c343314c278b0a13da610c5fb09ed30761fe841a9833073c1cc4c1587d20f02608c5f71c9d30361748dfc98131a6c1884c018e6a2ff6083859f08412fe6253815297eb1adc3924bf187d2399a5f6c57f07312fa618282c497cf04a45f0c4a702a12f5e23683bc97a704742104bcf891a3d525e5c23302660a025e4c33308412f0627b85f3032609fa2f9c5f30bf213da3a1c62d0e852eee1c08bc087cf03741f34b83859e3dba37bc04d0ded14661cb8b8289f3146427c44ff844613fa118c171046107260b781c8872b0c741ca46cd863a1b32367c31d0d9d2ec616a8bb0974312a45d04b9f85ea2e7a5ccc4ab17312d8e2558b6293b70b8c4ed487385b221ca32dc4af0cb51fb624887ec9773121479a4b8f89622e3a5dbc0431d912ed61bf8e60831b010c0c64bb38602396c757865e9763122c7b94baf89160c446fd8f72975b1bcc1dd81ea9753132c1fb4ba589521da46f4877502a62e8e1018f1097430bec329473d85b2123435b8ded02921cf439a451b8b3e186439a82810ed2048c28d4b9f894a3bca5cdc4ad060e197a5ccc39707d60f525cac4871ea92e462548de90eea054413586528e4b122c3924b8f8612033c0ae4b8b894212ea5c3c5cb083d2e0e5f883be970308d44774b798d0617725bac49f16df120425d4b6389220fac26646978d2e05425afc4b3061a198c0998f2f0dd903be036802d01dd2d6e17a8e0a96b312ec5aace510ca52d4e259830d0cbd2a4e22d84651427172c79149db8b8a1922477c20f042601cc7874875859e3bf2439c48d0295196e2c185f50cb51fb61cb83eb07851db60a587638d7e1dcc31e474b890212f23a4c5690c991d1e2be84f68e631a740a94725810a052a377c5f51d391bb6186876c850b03a4142458d80723a5c76e40df8286051406f451f8b86192a23ac47518d231941b28c4a88eb11d46298359189d11d61a98351190111ae00d8e7c870f0fa42b5434d88ea11ac2c580cd07a1065e2b5809b0ad9037e0b9803b0045013e1da86f2808b0094013c045004e013c06f8b7500c21fb2022c02703822eba013c04f08ea0ab423584630a060e1c030802901be065c292858d00b2009c2a58eb90ec2187430d864b0ad60fa41e84027870e018402780df004e06f461f4027809e0e1c03080df0b1a0ad40228026856b06f46154045869e3932013c51f009e0e1c03080df0e4a009c014804501b60d320cbc197009e0e1c03080df0052016c2c64197832e0e1c030804f01be149c2c641978a060e1c03080290016062c00d804f01be05cc15f82b5057611c41408e990b1a01640cb82130a9613dc2dc859c80c300ec0304387809e2f9c5c8432b870e2dd45af81af16c5018628781e90311013e09d804f06561bbc3768055005206cc0308bce8ddf015423a846b08c611c401481b300c21d8a376c055085a00a40d9806117e90cae19581a7183210b4608432b834e2f4a0b6c38300d501860f48060805710ac1e340258656328c012802b19123244639838116f210ac6578c3b035a3084216816c865731cc6488c3b035e10ac2168c21195e05b671a8be0804b0094195805502da2de2195c6ed06563082376c02500a631cc5f0842d19211a8615f82ad028a027c050803b03d900960158c89004a05b45bc80f3065b00c4035402b8dda1a845d4802b07b60afc15681ed01e20cb2376cb79005606d45fe46a383da0cb623a8463028a028404e803d077900ae3508ba907b611d40a18463028a00ec3778c210e620cb47218c5b077a3a0c63980d30dda039c5bc802b0d450cb61ed847508d60f440288b790dde0cb2398cc7306b23242377c3db08ea11ac377805907a11bbe1ed847508d60f443508ba9028a00ec1ed846308ea050c72183bd01d23a0a350c07b0dde2eec39886a106570cac5bc47319842016401446a18dde2eec03d86a08ddf029c376c3db1a351b2e25481528d4301440124689891a0b6431e45379bd60c42280c14102d50f9e1ad83e6870f06a40e08c1c865b3084195c1ad1875037e06f8b6a81df1cc408940df96e200a45d98b5f00b60caa06dc0ef01be035c06d8b5281bf00a406f8b8b00ae2e7c5c7842d1745037e07780df16aa03bc06f8b7101be03bc0148b6b00ae037c077832b885a2d62077c02900a6014419580ef085a2e7c06b8bb486572e3c06b8bb081df2e8c06b8bb681db03bc076835506d631a2077cc4b18ae0d7c62940ed81de31ba017c50d006e0df429b4029805e00a40df813b009f2f5c615842d186500be01480ed009e00ba076c32b02e605d47bc402f8656315c0768ba5005200bc1e58bb901ae118c23880f7027a323420e8bcb08162502077c353191903b607682bf056a084c07740ed865600bc0148025057e050c15682bb028a03b4196802300d6138c27883e90ad615bc0f5818b1956190409e825e865b) (ReplayFast.packedGroup 6 0xb640c088729fef07c40f6803b1da93fd600f8011013d2d1e192832108352b3e01d803904b5146e5a3851b159d2d1e2f685e5168d3ef67de86e2984f15fc6134b819f9a2e027dfc2e31f7e193a7f9c2e300263da47f8c25f007e09727f7c6690bb93fb6010801301393fae25482fb02a13fa617185d1092e193a7f3c13d1fc51b2e17d86ca9fcb12541e2846d08453f8e0c4803504b5332e0d78cca9fc315645914fdf8966033c2c48fb29fbb08ac1138a089fb715d405382109fb313bc27386049faf0ccc7144fd58a1615b27e9c52d0c093f467978654873f07441cf4fcf82ee05d41074f059e220bec2548f048313096c28981889f972b245a18fcb1389358e31a8d629f9b16042c384f69f971dd4646862d05e637a43ba86cb04da029c36c81c504253f260678b8f1f86016c106426d85ea12a45d0826d02a13f1e0b089c4987718cc61d40ed81da3f161138a2a9f87084c106852b033500ce17185c500653f0635b8f549e4712a417d8de90eea3c8a7a4c3071e91144e12d851304bd05660ac810097d308cc5f44fbf84ba143c6444fbd8eea2e827d7c03d1d213eb62fb82809f5337bc39a4fa5892a0ef27cac6ad022538967128bce83031afc0c04f3d8d6a0be46f48c3693bb088411389dc9e2712cc6fc4eff9bf60c42721c5e507f61a5e253869694ab014402a820c917312c46fc4331826a3cf2076c22b01da2bda195c22b14a9095677f831681db03b47d581cb05c20bfc18b8e430ce618bc73680d304aa37d402280db0aa21a840f68173030a0cac0c888b886573e94195425581da3eac0e582e105fe0c5c72181610cd219cc3178e6d01a60cc47ca8179046e3c4c295819b002a006c7df87411da207b404f82551c013c4e0e582ff1d16315c2758e529c870b840c18f131c853e564e28de716850cc673681cb05c2034c162804501b6154435081ed013605cc0c2833106563e545c6432b8a7e1dac19543319f4a0154198819a9f4b01142a88463028a072c29f820d079601447b580229f3b14ac2c54f9b8cd20c5a7ccc4af0cc2197c2be8c209f2f0b842e785650c913e562938fa89d0702140a34e3b85b21c92076c22b01da3eac17f8af69ad706f40e081a91ad532362ba8f1098b72d6c35f87731e7530fe2f088f096b7041c588c2d91be12b2e30f867881db03b44d6c22b15ed146e2f08aca81db3e647d5851b032203b4170831702ea19e431888b991663e5a28dcf991f5603b41708317039619e41a6c5891c9e14b462b40ed85c23eac18b866d02c23e640ba8b4101da06440c9834d0c6a13c47cb434d84663abc170834d050204e412f85b909ee1f3c45c82fb0952146a1a6c23305c2177c7ce87cf1f4a22e2076cfab05c20c5c33681611f32072c5a08c3f042614ac0cd80d303963efc005801b05c216042358633046e16e462d847101b60d347418c8d076e0fa42ef861d01da2c444d68b5b1f3530fe7cc8fab039630fc7ca8c3f0a4e1374275873900b205d40638e53046a04547368fad08de11a423985cb020a0f3c720813b1c763edc02f8b0e9f2b139c26e82e11f293e661708fab062e3e6429f8b411f5e3ef27dfc00b002a0b840c281ed03d6159c04f4fbd8b1219e26f3c2fb1bcd3ebe17083170cda2d0c29f85751f5e1dd478889c49dbb0b6476e4fbb846609f27cccfab03963e627cfc07b1f3d1db616c848d0ed906063b981809f7303143844fb796ca06fc5bb4fb588b6117c1ec4fa98a720b847d44fb3872e0f627d8c47307b13ebe24682d905c21ad43b48df110e63cec31e810700f6097c2a882b903e13eb6170826104be060c6324fab844229b27d4c1850a0a09727cec2331f393e9e2ba83d29f4b0bec7cdc4a91f35180629286009e6f0b646f886bf1e6d1d1e257865b0e8e1982713c4a705f62e7c0948e269f470be478b4fa1820e04fa7cfc69910e53e7675785f29f37194c39e87789d930b647644f99819e08327cbc0d31bea39b40a2804501b6008c2a8809b0d413e560c181ed032e07aa6f3c1cb041a14fc05385751bce1b2a7c9c193041d3e46109820d0a563e3602a819a9bcf379c7884f7786163dda7c5c5f716a53e1e2048d7e9f0b12241d7863c978308cc7578df50c662f02792c4951e493e0e167863a9f0304e45c74bc1846637d4181863517813dfe2e5811d04c13de633285dc9eef16142bf8c5a98df074c6374f75873a15f42a74f7386161614107852d18553dbe2e88bc89e6b0b343924f2f98121dfa5c0c2b105722e02791cba11dd20542787c45d08da0f12783c13b0dda05aa780c17918c93a961778ea49de73c4471c86ca9dcf346c0b54edd9bda1adc24688730c7a01ec2a88ed098e716246394ec99bda1adc170848d0e7a21cc31e82b91e013af631a81cf05893abe17081850b92097261bc4a9186d3a963b4877317232e44604471b82621c6a751c05100d5328e2fb8ca29d4304f41304e9d8b72097a065c1850b920982062c0cb01893a66069816a9d2f123431e4e7d845a1b62608cc1116f139be17b81529ca703347294e6d828608d46f94e61891a0b647128148992303246484e43830604641304e2d815a0bdc5fc4e259c1e1cd2711c299051a2b2a70fc1831d09382e02d81989bd7175412f4d1b82662e3a617c495185d32be1308bb7084132ae17582ed12e5329e17082b904a607aa062c0c50045)) (q (ReplayFast.packedGroup 6 0x3bfa876c2f305f6293a5d2c2eb1749431e25090c7097543ae16b863aa1d30b540a550b985aa42e2873c98d173e26aa77fceff0295439623483d0a0f302b483c50e39c1e1c82870c6b710e601ec17081f105721cf286fc73d10e60ae46f24b5989460bec5ac50dd84061b2a86dca431c4e296a737c0ad1cdd436639684bca0e7119483950d7802a002c04e50d5a13e12f2869c43b15e5434671389f4a19f128c35a86b71bd21cb4866c15301ba12f2865c46d08be107a864c2d502912d565aa84bca18f3c6c39550c589423ce2861cae3088e2bd2814c3052051430615882a704b9330e0cf81b5198542ce0b990b29c3f0b840f68e1f03e108663c282190f0d42fe1778742a17b11a423983cea177389c4ab4c57857208cc62b50b985b2283a5f4c14117d12ebe16a8bae9f6f3edc0de81c1187142de34e86caa16b0b340a5436f86de36a41ab8dbaa16705dc0f64d8986de33741aa8ce286df0d8c1b78d9a92b7256c11590a499a333440de81bf19d9334666881c11b1142c6282850904b942be5768085125d421e70c863a9ad73d8c5084d41888610ec4df4b3b888610ec59d4cd385c63da43274cc788b6421a662c4a116b133066b58cc5035606fc6604cc59ad6331c0d38cd299773504662819f197535060da81a91a8142b61668f7ca15742ac46a47e1844608a43f050ab9762237a04bc097004542a62878ee2a14f38d410850a591aa08944ad4259976e107412c841aa1471c2c208507f95d22ec450650778d6e2ec27bdcdb31b920d8c67440259ef600921a1c50d068540ce83f90768bf70c1c2fd9032a14304a47ac509f9c6205427acc4a31eb2054284ecc210cc5426e01a8ea29d0318c41198e80a13327d47b18916a12f127c25d415782ae04fa84ac119022a0312849c2b90556098a848c1150232394a847c235022a041202bc05700b23eea846c47f1f0531967028c650589422e37084bca11313a426e85d4a10f117c1e7508580ae014409f508390ea0b3c6fe508189460bb4398507f85320a344cc495b92b6089c46d507d851a25b283dc53702a541e617b8f8ea0ef269c148898ca0eb110c21d8af09eb7128c1768f5aa0e711b41ec4deb84be16442898deaa0e3127c21a506f89ea13ac3024ef38eea37a40e583031de541b67ee81219cea2f9a00bc017001604827fcc5b71ff141ae1cb809907da391a1eac3d508ee0ff47e65069892e12bc72b86471c42398c15385830cc1403624b900ca0cb196c25790650aba395a833c2ef05da272a832cec7202e0a9c32f5063892e398c325504387da357a74bc2d90d6e37b44398e9700f6410a825c13503220a0a7d5c301062d01de03b827488d7412c23584f684ef0fdc1e940ff84ee03fa06dc0db0bba3eaa00ec01d002e03422cbcdf90b2e11da235c46b00420342830c3cb07053f1e2b285c10c9103fe07f859904793f16117827385e609ca61bc497083526b62e58cf485eb04a417a40db968603b454d89ad1f8a036c3a48b2305a21c9435a8de9186e072c17f90311f8d30de53682f9186e3f1a82fc2f9186d401e1819006a0bb05f4515505b83260a0a82cc2df05fa408a82bc2df0a3d41562178150a0a70b3c31e426f87562c2a0fcc1f904dd0e261c483f6a0a316b46cb4fe196823f84515474985ca1d22827c2e50b6a192a802c2e5058937c68028df0a09b143c2b5504b803e006406850498abe159461050478bee198a822c2dd062d410e2a881eea08312bc27b8c210b06198a81fcdff0ed237a4716503d860219b418b503b9c1a1b9281cc2871ff540de17290358ad23fdc7004fcb85fe0b747e55033847609fa7e8c2ef1fa140c66f487751de540be164901ea05b170c700502b9fba383c5dc502982661c22813c2d90ef21dfc604cf21181140961e587088a3f125c28f50238ce60c5a810c031013d407e177901d852a0c4280dc6e30eea3c5a80acde90eea1b2c78880a7202940660ed86d8a02f1bbc808c499202140562ba8216a027389c56450118ac617043234ec789321934325855d0ac63b1a807c2fd062d40362e186469f1719947c54ca3860e328a790c2d91e413a1e33685dc85eb0bd42f68e87173d2d7e2fb8b5e81b7058406d500b8a1e402a799c1910419277611c82c481b7036c5a0418b8a12062a195c5b70a41036e7e289dd062a3eac19582fd03964034318866d01b538462c48f3281b703b454d8b3f05a60a5c6ff85a70ede1dc4369869910e601ec06d8e10a01b3eac4ee831506560bf44e28fcb1685277619582fd13ba0c5a805c0350315401e6f487751e460ae47794fcb839638343bc86c31de53f267eb846d1ccd0cae7e5900701a605ac19582ab054e3f22804c5c70b6e309a803cfcb13bb0b747e2432b93ba0caa802c24d0e69400e2e3862893bb3f2c16e89dc9fbb0b44243811102913f2e7e580d302d63eac8018fdc9ff70ba41884e0d85b2123435b8ded1c193f2e7e58b409de70bec7794fcb9f563fec0b08fc505a60bfc8028fcb0396401a5f3c2f317cd401e1a685890a7d401616c848d0d6a1da4706c8731c1a18f2801c1cb20030c247e44fff8a4a18226e1c6b702911ae60218dc2849f1ae4369824e9e431adc6f68df11517092c39a42738252129c1398f2102a12a065458a8105262ab2545c289051a2a2a7fec2ff062d3fee0768a9a9ff3171c27b4181891a) (ReplayFast.packedGroup 6 0x1ba628486e90d0e0fa47268b61034e2d92374c6e90a1211cc23483811dca1ddc079909b07b11d5e23485090eee3ec2079c2c1055e03ca374c5090dd214e42928ea116e51ba63ab86e917091d5e2158b728d0f18d4317856a83171a1c1a7818b1b222da2353c47308c20efc03083bc83171d5c353803f023a062a3abc6a7069e14f434387570d722da23abc46108de2e1a353c6a70d0e2ddc63883611b891a9e34386a706c63d0a353ce3f16d903ce07981f08d0f1a1c0288469003618d4239863302e61a9c3ab8c710a121d6c27b47578d0e015460981af1b711a9e34380550d4e0d7c6dc81af18351a9e343805108d2015423986a70eae1d6e29183d88eaf307c0d38c388d4f1a1c00d86350c6605cc6c984f70a1231641a98c8e8d0f00d41a7806b01ee0d3c01a806b08e61184237808d176e1ae43798d910132284c1e1853d0aa21a1c3538c6706be321a353c37106b231c2343cc6d191e0d6c649408d811a1a1c636835119051a1e1b2835318cd02366268c5106b23152002c7570eb61a1c353800501191c8e39181f09e870ddc6364f2f87e221ea757c52d1d4310ac5c24e3f86be2dca393c6330c621c9a6ebc4cb19051ba630e8b88808f0d8c02386e89b8b323c1b18b7296d32da45b98c6d06ae31525b4cdc516d20d846264dc586a60db45b64db9986a0d7c61646118c22185c6234db1946629d410d8afe97bf2f7c638842d191d365e09d8bde9b2718d431981730642145427b4c93992600bc6414d7f9b220fcc76b4d7980aa00d40354d61929e156449c4d5991ea08944944d5785de11fc87d4d558c623dda6a8c2dd1c193466181909c8b1b163429e4cfb85c6124c7a14cd58dca1b9c666c6b71bda1b8465ec7290e6918e61478ffa865f0e5c71f432d865a0cbc67344d38b66134c2ad461b869e16360bf85250a7509be1378db91b3e0d946de432f9b3e0db46de432d865a33c41ab8daa865b0d4c1b08cde84df09bc6d583511b9909be1ac8da706a636e212ac43b16e905fe12a85070a06142429a861b0c3a177c2c6832d02fe0984083826f065e2b741468ab70bee18e458b432f8c3a09bc0d98cd484df0cbc30e861b0a0e14d46c6826f161a3e1c6cb432f8c3a141c65e426f8a123dfc0bfc61d0c3614d428485030a0e09542c6832d02fe2a34137832f0842041c2ef828d150617dc5528639894a3ce43bc85ad8d6e2c42197c5070a6a05fc54a861d197909be0bf861d0a6a14242838a9904de0cbc7c38d8c865f2a6454a843d221509be29a817f152a187430d8ccc82ff187430d85350a12140c28382550b1a0cb42d68add052605fc8288b0c82ff0a4c6cb8cc90526363468c8cfb0c7209bc6a9817f065d351e7978f38865f1084083832f093e3d746ef432f8c160cba67dc2931b2516b630e861b0a12141c67d85ac9a3335fc1248d5899f7108468c8cfb027a35e268cc421027a442267dc42106da04f47504cbd9b1a32f46bf4cd58a0e14246b08d66999b10f46eb45ad8c3a186c29a85090a06141c12a858d065a16b457782931b1a35fc30e8cbd86a636122d6c5ad19a916364ed900d18de404432384930b1a2bdc5738a8d14162b74577832902fa111c6ab458d997a2a545868a1516160a4c088817d011634642c68cfa997b32f41498a9b153235548824cbd9b62351c65e8ccd088e2a626a3cd511a8e10241128a229b6335f46a58d5502fa288c1948a1a9aab2a641948a96999b417454d4cbd82fa41742238a22865b095428385090a6a2c041968cbd1b622cd47bf8aa305262c546aa8ccc9b6310f458a4cbd865a186c29a850704aa2c0458a8cbd166a111c5a081670456253a196c61d04aa2c046c68293051a2a8c56982331d5e2c041128a3484ab0cb430d85030c3a14240b29101129e09541138a34999f123c20d4ccd999a0d4c6674d6d820e1082196c165065933566eb8db106a63712196c61d065a05a466a843b22190cb628385030a1214d430d861d065a05946b6426f87b63e941b2826e9af3443c66f4d6da21235b42108cc9020e3dfc0b48cd508fe35e454a82d302921adc39690d72223127c25e50d787b63e946a14d799d4235561b683611af206e46aa4ea199be0d4c6734d6d961a250402f8cf1161a05a42208cd4865b05941964cc988da117c20d432d8a06142429a861b0c3a3a846648a9904aa2504511832d02fa020c67e4d4f88ca13326a1cd4312620f7449c4d4387c60f845854cd581b62522664c5070c3632f609e8420865b435c19641a3834632f466a81a11991068e0d181b9035a350a0d1cd4f034635b25aac4a116a9443e6ac81b91afd0cbe204832ea21336348848d66a21b18742848d8d221706cc6b35109837233c212ac2dd04a9441e1949105888e36aa881ce1b097135866b083531ab1440616f8648a1ff123425b8e190e6943f673a8150a1f70b3c5c58cc50e5a1ccc6f6869b21f33e0c307831099eb08cc67a4b81846e2e0280bc665201a2d4c2ae9016a0cb199483250578ce6415a87bc30b0cb90e662ae8398a1eb158c2e6864ea1e70bec78b50f185924072877c49f088612ea85cc2d102913e2602c8f889edf0be46624e8389163a0a1f3c11d1edd013602683e69f8f0b3485c4c6f85ca3f1a5f6c1d317d90e7e063839e8b0316046374fcf857e01142a882ad03e123be7e788ee9eaf12a47ab4eff859a)))) (q (q (q (ReplayFast.packedGroup 6 0x36646d083830c3a10ac6d2404986f6062c24683ad009221cc35b872d2221012645e807b06f60c841c3818b075a21ec24683230baa1c74042808b0e7e1cd43b886e1097a12741c2804907a11cfe1bd8321070e1cfc30a8d7a8e7f169c1bd818b075a12fc3ab872c8e3b0dec190818b075a18dc39f871d0e5a11a424d45d5864218dc271832309ea399c2ea8da30b4a22823abcded0d1215443fb90e110610e1e43d875707e20e1a3abc37b03160eb443d848d10e61aec35b87030e5a12f422b83b307d21cfe7848892870f0e1c3d747238b4a43fa1c3c07b070e0214391438790f618dc27884e3070d1c8e43d83e906f6062c1d687230c6e0c8424d88931e1211a4396472386460c841e288930e3b1c740838f371622221c35f87730e6a167c5a3471d86420c9438e87710dc212fc224841d110d1c7616c8321064a1cd477e859f0846221a0c5c71d0996131c0c5471d8642369c6288c4f0dd10eb643d8321075a18461f8844e875b22d4246863709c613d419087a90d4e03b481586eb0bae226c3b884210d322d6a05fc323096202fc1e8437b804a21ea0c0c2ef062100961ed83210c220e14034802506f61244353902b0302226a012c63709e2138c00980210ad6027c44783ad0dee12ac01246f789e213ac27184f5115d1a9e3d480ed1059009619083db004a1bdc1d78daf18ba1a9a37bc3211a062e7435346e9898a1a9e2648df88c230f6c190849f0c221cb435b8ded09f221cc344807b0aa20f04447461187b60c841c2848d097618440c0861788762282308c88f07c201a43d745158886229227cc2d90d6e37b47c2887288d31adc6f68c011621113e0348384875b0eb41d5876c881f383c344440b8d6e37b4588840f0e690df61908325091e0df462d841c86fb0c841928cce86f70c8c1908f6b077e154413dc07b0ed90676204840b1cc1062e1908c6118c6130c6fc418186460c84192849508363e941df859f0aa201ec0c040f386420dcc1b08d9880cf16440ce827b0c0a182430c85dc80c3152c2a6821280a71374273856e809f01b406a86f6808f174467a4043883a3c7c20f402f80c2364c033802f1906010c64380470a5a2f6463340478356305a021c02f0d4e0182017c0610a2a2edc16082af009e018401786e91b260df41bd861100c20dec017860b008e1ba431786310cf2185a017c02f09f2113c37480611b26070c0d78b6d1d5e2d82017c4f9089e018435c8bb70086062c23482b708c20af4237837d005e03cc84d8d7900d63644509805304fa2f540ae8ab90252263a27cc0610a2a2edc16082af09f20df4017872289f301846c984f916da2e5c63844f9889e1ba40308d9309f20dec5b98b7689f3018428a8bb705820abc027c04f0e45113e37480611b2613e45b2844f1872149460d8b9689f31ba40308bb700860df401780f300d630b4029875a889f30b43748c1b00c2364c29681ab1815011e37480611b26062c6bf83eb0de60df41bd87571132113c61e8c3916ca30b42158047188d113e20284b5170e070c5b68b7b0856113c5c2871d0a521cfc27c8b7e970f2ddc6388b73885632a429681ad183d226603086e907d61bcc1bd837d1b26184426586168c2330e45b286110a5a06c460546178c2e32b2374c061176e1ba40308c350de60df41bd8b730386323a374c2c1055e0edc1da81f0808f14a42968c411816011c27c406780c2364c03383db0a5242f20b6c2d91bfa1a22033c16d00c2364c44c80670dd12266295826880cf15d403346e998ee32c42158c9484d306ac0df8c0a82db05b4030826906fe0f6c28a83210c6a18cc61c81a7170e307a134c0611b261ae40c582b7057a36443748c71185a14942938c7904fe304c1348ab68dd3047415782bd04be172c29e8c39191e069c60f852d085632a2353cc591b251a1e1f08b2482db01846c98fb70a46019e1ed90bc80c305b41ed86a700c205cc0338509189a1a1c63a83ab217a18d43198523111e13da033c06118e21ba40b683db217a05b41ed80668dd306ac609468782da0f6c353875682db01840b686870aa21ba45d38c710a122db41c08ee50eee03cc44c8c76974f01840de8c2c972f30b429381ad18251ba603086e8913300d42ba847308d23a8c1ec468780c231d43438c710dd306fc61646878a1e1a1c3748b6d0352304c1f48e4c8dd32eec60981a7185905b663380618dd242f403086e908e611a41e88739182e069c6184061981e1ba4353863508e618cc234863102e630a403085090a4613dc0098ecd0d0e162c1e88739019e05b461181a7187905b615b8631075622646f387ca80c3303c5cb83ab075a05b46528061174d05b66148c0f172e0eb40b64b978dd21a9c0c58383161505b6374847308d20f443748739172e00ec0d581c116c20144073816c972f06ac5cb406788e611a40334c0f981e30a637490bc981f322c39c8c0f034e30a2645c6e908e6439262cc52321792f662158c8a970f39e485e47578c6a18bc82646e98dd23edc3ab86e9170e10b46cb4b87970e10b43ab4b87970e04ec5eacbd5035e2f625c3c757170e06fc60dc42b188d2e1e3ab842d1c6a06fc5ec47578eae06fc61a4757991e1ba63748b8708561d5a5c3c1bd18691d5e3748757170e38d40de81a918152e1e0de8c350eb710b45ec4757837a311a374c6e901ee1ba41c0909b0ead) (ReplayFast.packedGroup 6 0x103e20787ae889f13ac27183210a720e0a05fc06b031621ec461849f09020eb4450843b0ae6219c166844f0e1e126444780bf09721cb435b872502be1eba05fc88f07c202fc3d7444f8316230c1d688a108761994240849f00d621ec19087d70df212e41ed844f0a7d1be62b988670316230c1d688a10e561cb46f486b717ce13047ee88470246108c41845738316230c1d688a108761994240849f0ca20c3c0b085731fba059435b853f0df10f3e1ed83ce8fd7440c7ee47e58cca328a1e7c4af00360c8c0108e73079d1f863d783e310f51f7672f83108f9f1edc7b287fe8f830b94710470f82821c3a3d4ce3109711e8e0c587dc8eb70c145e5470f8c623c4a192c11d0649104e7ee870f08251d5e11987028ea737bc7be428b85de0a2a39fc2db1e551c7624c80328e07171437bc2e304bd108e11983071f590c9619083250ba2125c211428b8592406c80f4273845e0a2c2f282728dd30c84192849708391aee6fd81488763369c1d88d068d5708cc353c2fd04f9184617c90c68bab0bbc662457390ce20c4465855985b63eaa29fc01b064600841ed84af0bba39c2263c72d1bda2ee2261c22b178d09be33f862284170f8425e41558b962f4a024c49d07de12ac0aa84cd092601ac02488c282ab130c27584e302aa19c429c4155893a0fbc13784ab06460f4427584f1098e162c10580cf0aea029c19083850986138c29c861d02760a0c0c587dd11a6055442644c9892612b433384cc898f130c27584e30cd614e2261c321093a0fbc1c1449d80d621ea23ac18b10fd11a67048874887b176c314440f8fae02b440d436f911e15643fb419d85fe310a059c2ff0a7d02363a986ab016501ae0358441088a02340ce88b5075a062c45b40f38c320292035c34f09c613ac1b7840f06de0c846cd8013003603cc1a7806b06ce03dc6d9436f869e13ac271853b0026006c079834f00d60c8407b836f1b420d546e4436f86b60d446d440f3869e13ac271832101e614ec1b7440b8316230a203c839022242e21b7c36f06c20ddc1b68d9c875b170c1d640f381e613c427584e309ea101c22088ae880f138c275834f0642362429d8cec875b0c841928c36833b110421e889a81e70c845b483ad01e6101c1a9836116ce0672203c3ad01e60c845b4840716d60672203c3ad01e60c845b48b5703390eb61908b69080e0eb40cec323064a06721d6c321075a3374671835119d10eb619083ad064236841ab8db2880f0c845ab8b7086f7128c17990d484df12ac619418b86f6017c046c18b06420234137847507b6132c35d835318f502360c58321011a0f6c265861106a631fa137c32306420c94374826f033b131c261847683170c8c190832503160f6c13784c9098a023423a847681e703cc190840a80bf06741bd834f09d6138c190805f080e36846cd835b0a7636a2203c34f09d6138c203835106ce103e29d8dba880f0d3c27584e31b660d5429d8dc880bf06741bd805f069e04ec27584e3080e0d941b583530a7636d2203c321080e36642168d28880f0d3c27584e306420d641b8853b1b39017e0ce837b0642017c203840b881633641ac8cda88170d941a98ce0880f33a4203835119c5101e1908cdc80bf06741bd8321081e017c39680f3097e0eb61b4835d1b3503ce1b680f280bf0dec16c83210d6e37b420588730d1201ec2a883c100be1e8c0af81650f96215c251840719aa0eb2207c19d06f60b64190805f0f52057c0b287cf10be101c37286b71bda21cc3448551081601ec1e0888888170dec19084f9093a03cc6d04407837a3df21d9c40f162106760ce86f68753438c5d8437d85ba40f20cec19d06420df4396846911410df61ed837b088212fa196c16f02e21a3a0cec3db06f61bdc22384bf0e5a1adc6f68b110e6a101c0ce815f07da37b434486b710e61234315888f0fae0ea425186da833b0f6c1bd86f7088e12fc3968ded0d12154435b887300f60b6477e872b1bd20674815834f06420fdc2b9845b065a0df46a883b3179e1eba1d9c3230fca1fec0b082db0f7a3d5c81e880286fb20c416d84f109d6006c191802102c2034439e83d90466162c1d9837d0f2e2f9c3c043b390122f9c3e0437d864222f43eb866d015a344a196c37b069e0fdc1ed86f7088e12fc3968ded0d121cd435b887316220674815863702d60cb41be878f100e088c412437d8c6e0d3c1fb816b06fa0cb61908b8f1fbe04ec33f832c86fb1544190834f07ee01ec2b9845b0b3e041c1be825f05c207842b887e10fd50df631b84eb00360c8415882331c6636ac19086830cfe35c46be837d07963c1c0d68cdc86fb0c84331861b035e36a20ced02b07b60dec194840b033a1cb425f86a707da22221bdc87b07660df4024889b2056115c353404986fa01241bd85d50e0606744504703898e13246e645d580920dec2ea819d0c221aec2558df88d7732042658c9c8c23375c65045d591420df61be83b30ded115e190861087670dec246911108ae0ecc43d83210e5a1adc6f688730d1201ec2a88c1488af012422b872d093b1adc6f6887307621a2222bc37b091a444205fc3f1017d0ece1bd848d22220124190872d08160eb6234888680930dec43d818b00920fc41f486f7111e12343d78e3b010a1aec35b87030e5a0ecc22b84bc870f0214776404980920dec43d83211b4e)) (q (ReplayFast.packedGroup 6 0x2faa0dcc1b9037b00bc0de8b6503662d720dec02f036a06f45f541b989ea06e415b82bd027604f4124803101e2396413e84eb049a31b45ee843319350936017824d0a2a2f42126c42f085a31e2124c02f057a0abc12d81b90c6a0b0423984610c5e18c423781eb078a07741a483c3176a107412685050492279c4f5832918aa317c2068bc4849300bc1248beb180a092c5df424d8c5e18cc01782bd055e096c2378461083a176c511840913da09265e68249049a2f0a1e2c5030ad90f0e230846f08e60b04157802f03d60af412d81b90c5e18c40ee8349176a287c4f4841d205628621a4c3c50786141c01b834909962b2c20f453f8a4e3e3228ac1b3033e302a275c61d09d513d60178bfb036630e2278c48d1dfd130e0db819f183d077601781dd09862ffa0eec1df03ba2eaa261c1e1172506e6624802f180e130c0dc8b8889d718cc31886008987328409d8be5085a31fa23cc2ed059a1204867814a88af01ac0f6405780260c0c0e582331bea39b40a28fcf159e008c02b8f32853b0ae4155825a812f004c04880968317004c287874080d7004c06f802880bf0a741884049820e377a009c06b10f6012402f801308ae05aa02fc18b1186017c0a0862f092e22e202fc47902be058c45984c302be017c23c822b0f4d017e0af816300be232c459848108f20bbc6628b8b0e561dd45cf872d0d6e177c7ee84eb0f2e1d6c3c744eb845611e2271c69b017f0b3431c405f80be30ac0b18013116602fc05286830e1e1264240815f08f241bc37c8133212e1cb435b8b8f09c6088c3d744e388f20b3440887250f1112762f08f3888f3004c433446b8dc63df2207c6810c7d102e2408b8b1cbe0dba1e7cf5b0406431a1b7c2cd0301004e0b28012804b0a6c0a5401b8ce61d22009c1610036004c23c86730815004e40d84eb09e213d4271846b009222cc009836f07b600942b9436f809222cc00d80bf0fae0bdc3e5840f02a637a4395874a8037006c45e420185fa1a7a00dc01b0bbe08042f088ca8403017c1808e9a8037182c00984eb00360f3c0b0849d1c660bf4822836f103601244598481009222cc3e584eb09e213d4271846b00be0f4c1ed84bd0bfe1cac3ba840f00be345410086531195127602f80131d16029c17f81610c160b7418b849d06de13ac27a85fe893b393c3eb88f111950f3e0b0805f002602cc40d804911661f5c207848109460bdc0a98de90e56012445987d7094623c425e83cf119511e6009844f85ba3ff21d8c4a104150c8e3348e5a864319cc4ed41e39f821cb2051c1c3037632fa015c4431ec5004e0518165009222cc180801307b600aa051c16500260f6c02488b302c2028c18b82df03c5028e00983db009222cc05181e38f46128c240818b1eba1f3a051c01307b601244598669005712043d788cb094212f439686b71eca1fda010d0311c6d004e0b2805f0642004c7f68d2080271274190838309e2138c2b78479089e004c19185151b6e372c30e802a802711e42278321070a3b9465c84f109c615bc3398013064200846e780a30762078c683451589e2138c2b783231b9d11e60b280490ae622ca204c02f17ee2fbc2048c0488eb1a5431e41e383c61fc21e5ccc319710f261778f1a835334fc0d48cb6877b077c67e43ad814e3c121b7c66908150c8e1b788c2804b0c8c190872f07a20efc1de84ab013215a445988c3004a1f820cec2e31e81017e2ba84f109d601ac02488b3075a0f6c0ce805f0b160f241e5862f08ea0fc44418853090242fa23ac049116605ac0a08d1b1bf211e4433847505de0ba442844758e86232a1e5c8b308ea0fa430b405f809222cc05f8515033a1a0c1d6806b00be0f2c1f8853e80bf017c43f453f916602fc0b5902920de2d4a28ac049116602fc0ce83ad07b60f2c29f816b0e1e40a424b8867059a1454399869b117a18e44234515897e095428a453f875a01ac797432585aa07840a5419d833a0eb4035818b064a0fa443f4325809222cc240819d075a01ac3178499064a19a438783c9079616241f483ed1bf220343ce87c7015a2ef2192c4990c5e0eb41ed8049116601ac2ba83c907d237e444181410e860bec3e3419d875a0f6c02488b300d615d4240819d0a7e185c3db84bd0e561cb43ba86b7064a052408386e910ee221c1f88780864b0a6c168865510720c9445547b78092127c459478182921c9408386e90f4d185e0c5848107b61fec43f889709421d0c1f884bd05361edc5fa872c8a7f102c3348301033a138c8228e951e96125c450419d88160674203c3010a7d067602488b309020eb41ed857509e213ac00d80130042162c1e483cb0ffe18bc0b0849d0c2e0fc43ef87bb013e128c25e872b0e5a1adc2038f650f0206740148eda8fff0eb42ba87fb02c2185e02488b307b612741f886168ff7062c46947cb8942128c3ef47bd805e0b0415781ec8f030c8c4018f570f791be645e8449114114fe16f8f9a875b0eb4035844f10f50eb602488b30aea13c427580bf0b1614fc1d6806b10f60124190838500d205aa1d6c165009222cc29f80bf00d60eb444187e10f8e0bec2408742875b0c841d683848a7f0c8c25880cf07a10eb609d8b8f0316012445980bf1196230c3eb83ad09020bec29f4617890212843a184bd05360bec396878117ea1f2a2b9c7af07c2223a29fc617218d) (ReplayFast.packedGroup 6 0xbd618386f8850b0b7c18081a283fb08ec2ce41a38cd2211c191419f8cca147a0bccf091ca243ca0bbd0070dc505d67bf8bb702a905ce3ee84ba81d308e40978e8e804f199c243401f85ca15a478540198fe613cc276817502ee05e40b98027033e0b7485981eb0aa2011417a8285003e06a42c58313075a068c07480188347068c68b81fd1aed0eb60b2878685eb05dc0bc863106020b12142c8bf02ee05cc16e81eb00f642cc2a8876c833f009c0cf8862835318bc802419f843e205a05ec0850ed9009e05e88630fe605d40b98027033e217c0d4861d037a145409d8d1f17e502f605e87f284b70c2c162421381d207aa05ec22b0f560b3405e87d31e62231c0ba821304b60c0c146884284b71e147be421382ea05dc107820d0aea0eb20adcba30d95034611782f4813f122c77f402785fe009a00fc09f01a618bc10982e5003e38140138500803f034c00f8313050a21da00fc0d10612007a068c09f1d31007e4318223102d006600c801f02b603420eec2d10e49027e069809f050a096a04fc0d30cea004400f825b03ba15ac04f425b82ee05cc43b825b03b921de0bb817305be07ac04e486788763d6242fc2dd02ea02cc17f90b3004e3ae40d447af85260c423c9c44116e91e2e1fd84128f0b1b8c6f4877509851d4e1678c0d0c751c8e16782950ea61baa378ce1921dd1a9e7d483108adb04a442f44e5859a0af2261c6cb1fb63c4218ac4490fe10af6251848106223bfc37186e700f637a43708153097a029c1ed80f8856b11fc25d4219814e03e205ec17502ee0c2405e41ff894219520efcfbd06dd077643182bd0f55027604e82ff02ca084c10c41a3840607fc686409d83461fcc0b284e50c5e13cc008801f013a15b40ee419f82ea05cc612819f180d06a60ba817304d2130c5fd41a382ee05e40d182df0569068e3f981a9034605dc00c8179058a077c01441a3862a068a1dec4bb1c3621ca0d1c1a90346077c0b981e10779077e008801f01e202720d4c1a30352059410987848353004400f81e10352059404e41a982ea05cc0ef81a9034e33e215ac2c502ca1a9a0d1c0451c0a084c0d140bd817a08320d1c2db062a1bc40d1816502e61e1409d817d056a1e4c1448d52834705cc0ba84f309ca15b40d146f182ca1e2a353c0110032007c04e8028804f05dc0bc82dd2166009c162456b8ad20b948594347868e107215ec2290fe50ad60ba81790d4d0a16008801f013a1d247fa425b85ca07aa129cd1f0de23572109c2270fe5065e1438fc4830717cc72540159ac223d2009c0131f9e0af417f8e6d03960b6c15d8acf0a0a0c5c00a825f04b63b84142403988921c8a009c2bd05fe072c16d8e051be600e400982ff05b60c5c00a803903d209840e58c3b0a160af46f980df030639b4282809b0a160bfc16d83170c8215ac2738c56830701cc0f482610a1619040e5854b032e42143d740df842613d410640139bc6061401d801280730af46fa82ff1be6072c16d81eb030600e43e380c71f8501662b4867880730b6c0e581eb05fe0af4768850f187638143a58e8b00b202ca00ac1cb057a0b6c17f8015194e3f3c1624015857a0bfc73681cb05b60c5c01c8505002a378c0c28253058a037c52a88670ed6187409c8b7d056a31a45ed843319310ad615a842d08562f8a433c2ff039600546f182db057a094c162828581be29545c64015857a15440228df505fe072c43384dd0ace0a14106819b02ca0052433c2ff057a15440228df305b6381401c8012857b05a415e82db005e097412d862f0c620bfc18b8acb027a3eda00ac0150016027a42fc43f1c8514de29b815090af05543798f7e8733074c1cc485387da3ac2428c44107c612fa426c5891d15211e15b865e9073127c3f84831894639ba416c4b10bb1062e0e5818a904b072c715818b841a380c0c581ea811b02342bd46bb859a1aec1b745ad820e16b240dcde9098120461998ab6901b0fbc6ad48098d6e37b45888df70c75201e1f784c89007199c171864a890f12b4249865f056e1982209c4870222104a3ffc5830afa09320f3c1e503ce0b123fdc4af1cc91fde1308bb71fc91d86172904f18de38842af824c856f14a4710854b056d1c162fb8b9a8d9f148c3b045458a8a01c406e83a307ca1b3c38247f188f612ea077cb1101de21ca3f0c4a90fc11fb635a876910e61a2403d85510fd91f8617d8de90eea1b2c32a80a70aea2e623efc2bd0c5e0abc017825b0bb51816251909f097116462c886190c0917fe3028e810bfd004e0098b808faf004c80b47cf802634623e5c01319a51f1e0098f008f77004c84a47b7802642423d7c01318c91e9e00990628f47004c83243d580260f523cec01320d11e5e0098ff88f1f004c824471b80261c6a3c4c01320811e060098ec68e97004c7e647478026309a3a0c01320111cbe00987468e1f004c7dc46f980263e62377c0131ca5031600980c48dd3004c648468b8026355230bc013189518060098bc08be7004c61045738026314a282c01311dd13de00986ee81bf004c06f44f580261d02275c0130be511d60098bb288e7004c717446f80263da2230c0131e5910260098f1c878b004c73f43c3802639e21a4c0131cc50ade009868a849b004c27b40238026008a124c67901b5001600285b2837311fc2508474836f06e40db802f037e))) (q (q (ReplayFast.packedGroup 6 0xcba3f0c31f063a05cc1518ec2818b0ffc06247c9895e068a142c4af0509131618f831b20e2387441c444b8cce177206ac16901aa21921c3cb11091a39a21bfc1610f9103561bf8879100e0e1c4468b63103e0fac402844b080a111425384c51182123406a445188de008c19f841c88972014305889f08961144264885f11911e563f087ec8dff174470046fb8f2a0de62178ba081ab0b3c3158319063e0c6c18e82ed094e1c3437f86fd0db61bec35a86c306f221cc06a8152900b22ec40288c90c5a0e1c446831f063a207433888c102c61f5424684a90dfa1fb240ec38716c62232402c387111a19ac5b1438786fe21e440f83df070d1e363c68805015a1f0a228c8bb113e114446045a98c5a0c7c18e84a51dee2e7a209c5a9082509ee19988470b3e2f5c664855104f6399a1bfc37f100f058c3ea47b18b3e18f42a88bd686ff0dfc40387b0870f0c6418e8f3509160e1a3d8c8c90f620dfc40e867110be22ea3d8c7b1111920761bf849310191ec61bf8493101a0dfc338881d095218b418f831d09161b6c3bc816721e61ec240fc1670f5920761bf8493101a19d431684a9063e0c7424586fd0d6a3cd44324795863e0c7422c86c902a11c661678f7c8e2b3fac0a882ed10e10dfe1bf88c10e32059c2538715103a19ac176862b063e0c7424686fd0db61c4c35a86c30f2a1ec240ec62b063e0c7424686fd0db61ad436187ad1c7639bc5b185dd101d1c5646084a702ce1c64176862b063e0c7438a87b9091a1bf436d86b50d861e5685a80d702a51c561bf88c1094e1c64176862b063e0c7438a86db0ef21b0c82a8f388e3305a44324713859e18ac18f831d0dfa1b8c3b48f7d0c2a3e0a386c31f063a116436486bf02a603640a545a5820e1216034813e88a30c6418f85a5090a1c3443a43f3895a19ac266437f87e6129c1bf8715063e0c6c18e8c6b0db50dfe0b48167094e0c7c18d831d0d861c4c5f38437086a048c2ef837f10961e5441e862b091a0bb422c81530d7e035c85a437f8d860dfc0b48167091a1ed4115886c86ff13cc0b48167063e0c741bf88d10f6a21b431686cb1cde116440f86bf07de3b4c85a883501b20a4c6c3437f863e0c7431584590dba1afc3b8845106fe2d6c09f44519e7618921bfc31906360dfc6cd43f3894e0c7c18d831d08a223343158719109222243618713086e10d409185df111e116435f81670f6239bc71d8b1110e62074448810700f63b4c1f98fc910663f74451488f891a2332444c8cd0c5612344314719894e1a5e18f831b025210dc38c86c917cd114618f84510bcb179417981290d2d114622884a7063e0c6c18e884b0c5605a441e848d111e1b6c36e84350dca1dc44444451894e0c7c18d88930c5a178421a871308a2218a449c4a7063e0c6c18e8715112618ac36d86dd0dca1c4c3b88437086a048c0b485df0dd622244388823060e1a7a449c71511a20c1c25684a7063e0c6c0b381690f6a21b444784350bbe198c1118589103d223e18d871318d6218a38ac48d11811146228871521e5222616782ed21f1221e183802691070b6c73d487f8466144c23a869e82bb17cc0ae41ad9b1e33cc0d68d7490f737a43ba815a8def08cc37b4877904a122670d81dc876312241d84863863a0c7c36d485f8bc223c4053873787d61cda262c667098a217c59b44c5898a0b34176866710be21dc7be86e31bd2218a43bc295051e2a940238ad490bf1314176885f10c7054c05385d888a3114c22885e10869217e17786c70efa3c5a423c4951cc21cd408387711f3e3772421c4930c9d184e17782cf1aae11fc18886130c2a3be4862482588fa0ec20d1c30105be12640d14817885e10ac69147ff8562381a3ebc4ab07d63ab23c4cd231a4e10ac692401980321e223c2c0190f090abe00c82ae834700640d1428580320a120c1c01903051f3e00c87fe856f006415b476180321d82013c019004d015e00c8056812f006404b47cb80321f5a3ddc0190f9d1ede00c87ca8f4f00643dd47a380321eda3cec0190f4d1e5e00c87a287ab00641ea478f80321e723c0c0190f2d1d2e00c878e8e37006438d431380320c4a3a3c0190f011d0600c874a8e5f00643a3470f80321d02377c0190e5d1ba600c870e85eb006417a460180321bba062c019018917ce00c86e88b2f006430044f7803217ca275c01909ed11d600c84ea88e7006423a446f803211ca230c01908dd102600c8460879b0064204434980320d22126c0190499008e00c8022813b00642a58529079a165a00cc09d10c6089400c409d813a075400c47f3834235d20d2cd8f1ade06946a947df88fe3c345dc47dd9df243ca3e9cde90eea3fac7948ba083530c240d4403f976e00fc21047ab8e4a2cba3c4c67305be1e02132c0fb00961a12036c04b00da09923c3c3fd065d186e0bf90028787188c30d8628855f050c2308fce81e31ef431a83031c56072c10686330786140c157882501e23eda3c2c303039608340c8862f05ca1e14230814313b91e16172862f0606072c7e78e4910491c1614a81728df30c0c15c823b01bd187631987de83cf00bc0f3456d85e615b224ec4a10939019e29680668ad7123c406451585fa3912023c2e3008d140624c90f489e719ac38244ed8ac23062243c2b118890eb61688df0869b0c2c1a64313860e1e22008c0111fe5) (ReplayFast.packedGroup 6 0x10d431582d908b3116436e88630d7e1dc439687350e52227a002c00501b318ac21a400581b20c7418f88070902128c36e8771099e00142cf87351181133e40384a309020c7418f84590d7e036408383872172047441a4005900e1204251831d063e116436480d9000a0b3416882d910da20d439f8be710950016002831d063e201c24084a30dba1dc42a88689086b03644604005900e1204251831d063e116435f814b00f6432c431872d097a0f6c36e8771080a036472380050d122302002c8070902128c18e831f08b21afc0a5807b10c61cb425e80d9075e22540028855099e0bdc4078e150fde2f3c21a44cf900e120425188630e5a12f4386843582ca1e82002c31d063e201c24084a30dba1dc439a88630e5a12f422c86bf02960ebc0a4869b0d92136426b800109a2133c26a82ed10ea0c44389800480330064464418b8246169206cc807063610d40c588490b62199463e85a901b210d4403818b1092128c240831f063a116434d85ef05da0c44149828d105e1d5c42245ef900e128c24088630e5a12f42d48435031621242d8866510660594423870d05e622822d4c435100e062c42485b10cca128c240831f063a0a7c166845910661b240b28847106221e206cc435100e062c42485b10cca128c240831f063a041c2d4829b053e0b3422c886310661b2435f872d02ca054c0a384bd01b2211a2d4c107100e128c240831f063a052435a85a90df916c600c885f100d16a618d8c7c831716a40c588ba8b5310d440384a30032120418f831d20ae16a422c88630d921afc39684bd0b5e21c438a82cd05da377c22081230e1a041c44084850f7116be2e18497100e1204332819f201a0a9c1638149020e108420f850d08ca197c330854b09d516a600c88c90636199463e4435886a10144038481103a0a7c25184bb0e5a1adc0a4872b0e22062c31b801909ae001c000831f09a2133c18d869720e217bc3af86af0eb2044c2d785b1119e16a443482930fc116c62e18c96886b201c240881d053e128c25d872d0d6e0524385872b0e22062c31b801909ae0c7c268831b0d2e41c42f7875f0d5e1d6421a8fdd1152228c3f28840886b201c24084d70632001c000831f099e044c2d884108317201c305818b109210d437d88070902207414f84a309761cb435b8149020e0a8c7ac81230e661a6c385872b0e220c7c18d869720e2177c307885b10824074183869f1051183e403848106320c7c3078899082220f4411859f0ded1bee3058807109200644028870886b201c251860b03161204424881d0df60a8c7ac812309761cac388831f063619a434b90710bbe10d237dc8071092327a21ac0191152213c44c8201106d062e0c5880709461204221869721de207439982a3053e1a6c21a823b107910d60c588070886120440e82a3053e43bc399869b008e10d480e8864886b0a7c151882304770a64188418b900e128c00c848108861a5c40e85a9109e062c023883683170b4440386fb08860bf416f880709460064240881d09763d8c15185a90e561cb44008f8f0d6e029c05684350296208411d807b03163a2a37dc80700321204221881d0b5205943dc45a98cd2327a00cc80709020c7c18e862d09423b0c37d8019115e16a40b087d88b53201c240831f063a3db41bfc72d21dd00661bf88af100e1284240831f063a3db439684bd0c5a3b0c0b0878d00321f1417d870d02ca1e6c22387a4803322bc2d481610f86059400c47c386fe0c7c18e88071eda1de4240862d09423b0c2ef8ba110710066457867306fe201c18f831d114a1afc7b6872d0c46189c2e2853300321f6c41287ac8f1b22bc2d481610ce6201c18f831d09423db4361877905360b4416a86530bbe188c2e287c30fc61b2c22781650f191f6e4138fdd110916a61bf831d063e201c24084a10c5a1b743b888a50d7e3db4396889f11820b6465e437f915e201c2508481063e0c747b6872d097a0f6c31686dd0ee2229435f90570b5205240a5810700f61f6c39a863d1f0a167c2a890cb0ff6391c1bf47fb863a0c7c4038481094218b42d488af1eda1cb425e82fb0e1a05943d647db91621f6c17d87fa9163058445747fb900e120445784a1063e0c747b6872d097a18b438687fa8b5322bc82b880709020b1c16882d9106a172c67a85a9109500161258325000922be45787d5100e0c7c18e84810c5a128437d8ec2915f057c43288070942120418f831d1eda1cb425e88a50d7e42d407187ac91570b6c67a4647892e0d2432348a5900e120418f831d0c5a128422c47fb82ca1ed230dc301095e1fec377861b0cbd2286651884491370fb47544387863e0c741c34435894e0c7c18d8de90e220544774843491330c7c2094521892e192c32382a90ac6157427b81830a421cba44bc2cd0252129c29b4893872e2fc2448c5650c9d223e19e833f0f9e03147d9460d8c1a18ea40fc4af103d22261f48c2e8f9b0f7425e47c58f9a111c3e246599a8612f215bc659056d21e62ee881890eb128c23f82ed2199217e21d88a89093110c21d88a28df70c7c18e8ef705f61bea423c43b0f4920e621d87cc906710ec42d481f8d06197a40ec31f063a128c761480781aa22c2402c8a90c1f127c18c831f08f60c5426287e10e5a183c85147e1863e0c7425d87e10e560a7c37e46f188fe1bc437540c5818a)) (q (ReplayFast.packedGroup 6 0x1b242ac3031cf5213e05a80b90045212e1538e0c90933bcc26a48478aea3e4a422c0c10f09135616c847d09a91f7e22387de90830f8448144b99c3612e241fc12321f91af635e8f54907b14ac705483981f2017420448378b8a188a41ac5b5049920ce1ee8b1683870f844a840418082070a0d7c397035d20be343894c900f0bcc44b44ff900e034c27f46e98cca1ba2348c1410d210c6e257831a90530bf444147878c661e1a3eac2ed0fa91a9e16686a68a6f0bb429b405785c2015a25cc4810971209e17582e91489208e17582ef05da25e2410c2eb05da25d240ecde11ddd206643d872a901f120416681728c2b0b8c230864a8b1f2ec450840818e6a163c4398689011202042a985550c291ac63588008900f295c10e8a0a89ff13fc11489de900b3f1c0a547558eaa2382350c0450d423f3a400c72d0c1f37b430747fb85b20a8a3f9c8e51ece23621a5c0370695183e78a860e8eab3f7446b46058de62eb40f6458b8eaa43b4302454b8a96148c2c5445985fa135a055c0ab01521162350c5510d411d3e6f5820088330e2c1c285070ed5070e3a784190c9d06c631987290f7906be1f48729185d06960d287f3035e06ec6a241ad835a070c66b81b11add1fce3f98d6889d313a429d47a98d8637a435b8ded0e5632f23bbce8d0eed0d1e2e383468eab128c3d48830887b1d5421e47f583e2143c0f547ef89ae1ca23f5c74101651f8e1f08a608fc3120422387ea8fb70b643bc8ccd0ef90e0e1c1803707151f6617482eb11f91f5617782e91339115622a83148c3f187c31247cb89321eda1c3c481070d1f164d08fdd12f91f0e57a8fdd15211ee65538fdd16791ed656d8fdd150906a60e581a88f630f842c947ad8e5a1ccc34d85988f431e844a347a79d7e1b223d2cfdd12151e8648a902b12ad1e6e052830d2049170617285c11121187e17285330c3e1b2432743c5878a024c011425b8c62072c12d478d85da43c2398c4a30e611d7e1118a748ebb12d43418d8c8e9b0f84573474585de1cac5c887328e7f255422489468e53159c2b0824c878b0f1401141c3838606b238fc5c51c0114d6299853504990576184815c878b0f143b2471584462982389c2c920711c36577844715b91c2e59b8447162d16067b38ab2869316041a4470188ea188a37dc1930c2d1bbe172851e8dd331bc27546dd89d643da18cc4af061a05043178319065e026c04983ff0e361ba214fc665053d1b262b2855f04991b167de80be81af128c23f82fb219e21cc07180d7216d16661678f211ef909d613a85991fa50ec671d8e1b07611446168814a841720c46f4872b094611f410542158a220852359c6230b1a18a2357c5511e1d1a761328ea68d2f1084348c63109661e1c447468582721ba2262c6cd0989185622c84c48c1f1adc86f45ef87c63d7a182c2e1028208cc099830520523af43d3887e8b6739bc2d8ce751ec9070e0e18cca8b5f1f3c61545a985ae0a8a2d2cf3d1c75164e251869d1061136e28e858f0af61d3426744d98b661d7423c44d78c663922132c745099d0006000826480db000403640ef800203ba004c001001113460008684899f000438044c58002136a23cc0010e3d11660008690886f19ac2ee44358aea3f4220bc3db04f510463d8863a870f11e406b80e321010c7e706872c863b08cc39e41f98d861b1434786d703f10b1e25782c68637199463782c68633126470083970ad211dc2c98f0f1d62105c2888e41001e100a163c65f0be21bba15ac74903ea3802151cefd1c320c5214fc65b0ec109760c2825c84db1b8c3958769062204ae15a86152119036617d862d1bd21dd413686d881ab123435a8769064a1a2200cc2b31e45001e361877917423fac002c5df02460802000c001100e110c00240018002001616388ba8003201c24f80d50032000416380d9086a0c3440f85df100e120418f831b09761cac3889070800311640008019086a00144468fdf1c02206410d87f4800b1164403849f086a201c24084bb0e5a1adc79a84d8800701ec77f40018b3e201c240831f06320e1c25d872d0e16104418e8ec3053e1adc0a487330d361cac38882a3000a001c00180010636116405f901d02261ab4359812b086d116606c8864858f006422c85df058e201c44f843b098911661638435100e120418f831d16a61994460862b05b211641c3c49f100d0b1e1c384cf1182134421a80d90cca067c7c587cb0c7e0b1c41f88552072209a267c807093e201c240831f063a135c37e829f0b4a1cb435b85af0e4a133a2d2c807090210d425e83e109b3057c3d644cf899e10d226bc435100e120435a872b0b5e12f41f084ce870f201c240831f063a18ac16c8387111a127c37e84d58d6a1cac3b488731f0a12f21c3c807093e0b64315880709020c7c18e86fd070e1ad43958769020e21cc25e87350c7a01ec1ed859f0aa23c92268c6e70dc21b8c4038481063e0c6c18e84d109aa135c332849f18fa1bf226bc80704aa229a26ac6e3100e120418f831d09a9134637286b70dc6201c240831f063a16bc26884d58c56127c37e44d18dce1b8437286b7086a0364403848110da0b3485a8ddf093e1e4c03d8107097a21f41ed8fc9112a1c94267c15f0f6910d600287d481b300140b087d4800b201c240800501b22072002c8070946120418f831d000a) (ReplayFast.packedGroup 6 0x120453382ed04aa04ac39687570d6e0122095c43b1eb204a4524400594ea04ac0b28005025622fc23f90ef0e5a0b6c30748c185ae128c23f862b09763d8c39686b71bda1cf40a5863d045a08cc0ed88fd05e61a3a45fc22112ea128c4ef84431ec6240a095c12b14e922f617084a3117711fc40084ba825708840028975094611fc40a8a5705da0b3c13682a31bd213040a980ef0d6e1afc372872d0ee604ac38c40ef809603bc0a44005844222ec4ba8a77117a101c45f8a7b1c4e120417d8cc5149600147ac48bf880e128c24084bb0e561dd48798a7882df00b40b748bb917622f62218a74917708844ba84a314ae29d445cc2ed0532203a394c72d05b60c72110c2210e52058452b48b789320672015c49f154200ac4f6459b8b3608f245ac3e1152d08860af81610e520882459c43b15dd22c639682548d5f21cc344807b0d5d06be3c381ae8dd317dc3744221844224a2457c44308822b7a454cb9f155d1f2e22187ca914f12842408f631ece2832451cab113ea11247b147f79bda1adc16c8873162218f403d81070aa21fda44fc2e1063911e61f08f5e81fb0be431681c705aa12045ba90c71ede06e4395872d0e6615dc2f685570db21adc196847901fa0522394c15f0e5120d635b8ded1069226e1708700912b0fd413d4881843628d2436c28d15a907360e68764907b110c2f084810ba920d619288828f97178466247b780623a423c2cf65147116be30c85ae8e8f28f47b289568e53087c11589028e03172c4d68cf50c52188c11b8ffe8d4b39f4791465d891a18ac06a816d20323bfa228c49508a1196e83587870e51191e18385f70c8704bc6ea42a986063c8a007c2a90209002e007800b026d14866758f7b06be3382157c62f0f0a37d405c82ae8687196c57b41f3868607ca02fc5210a4a059402f453980021a92292c0990ad21264429415b8ef21b0c0ad42398472045c78c45218a42059457b4515846642c429c8e9f0a4a14522e6c5f920b5158e14380d08a43089451541838b9a14842ae85630b761cbc0c143bf867e0efa15bc49904663efc171830b0b9e0ada2e6cbed0a42191c2e68585030518863329011033e170c80682a9054e39542ae84eb049a197429186208bfb1c0417a86430bf91b7607d810f00d90e661f685d8856f16f415b872f1c8a0e640c98460856f126415b839909ed141625780c10a0916d6185866520221b743a382a90b6a1cbc1cc824c8b6b19942da8e548dbb139c2c286dc8e0315742b184f68d17192c710850b05e917f6280888110d915fe2b187ca8a0b162444d40df85620ae411b80de82ef05dc188420982be260a02fc05f1645022e05d802280bf2bdc0af808b0cb6271416682251456404c02f82c304120a4c54d405f967e017c14c8209159110d62e2870080bf12a459f805f051e10d200cc2b90031061617281cb03da380c18586311cda061428285850afe1a2c23187b6853f199414f425d84660b942fe84f708c20972409c4970c9e22040e7c1cf1ee9201e18390468f3b018c01146e9860e391434f883d0cc51b0608a811900451ac60918fa08c8b19944ed85c50abe1ba4311408b95ee057c045864516863cc432dc21f14d9192614688068c8b191457d83a9141119167f088a316861774245867f11463044564864507522d02322ca2f12c6414c2cec6c117cd0c6e0e68f3e8117022c3ce815f0d62204c5a1829f98de0b9432d831b053e0ac42ce8e57106a19222cec45d0abe1b2432286e90b39204e0af8b3f138a2b242b68273166218fc54d46b1945627143588ac88f3b022c3ce8ca316851e76045881305ca2cfc5a182f509ba137c7cb879d153610fc598481394562d0c2ee889e8117022c3328b428d6304845d84171851e201a045c08b02e22cfc3408af71e62057c16688950d6e1b9414c8f7d06220bac4b941718d02022c0b88af6887f0fec21f841282e3057c7988089059a087c0698a6f102625cc14c84a705da3df429b86e3024e37a40368bf882df1ac4089409f82de05c436c408b8116057c4538a09145a258c1768299013d229e16a8bb10d6e1b9459f8af7138a229614c8f7c914728ac44fca6d04362bda045c08b145508c62d382d30fb90026118800888d30bbc2348f168ef7120c44f402785c6009a36bce751cdd11ae247841e84e340ec38c42099de611aa0c7c7751bd240c4261820907a5017e25482ed0bc60a3c4788f39014e1dec3bf82110dae1a6c0c7805f04e1202616c8808914321ec35a489f8c5a0fec77b8f169133029c7d34897850e201a44ac48b21691b162f186c491231d041e941f39dae07ca320c641183a1b22077c0fb01dd223e2d382950d4d223617790271e22166436190dc910b1f8c47f488388fe414a440c5bb0b9a0c4a23cc62d05f23dbc36f85e70bd611e2041c919010627da43fc1d1004521f6111894e90f308944b245718436259227fc4ff0ae100ee01d850490eb273c6398a7690e31594320855f0e9621b675f831290d319b4807485583a22152432c2b90556097a23cc23108f1218e5d888ec90bf2a6482b8aa0903b064c05946138bda17845584597973e26620ecc0d5059e3a9406c81d90d110b0e2cb82c300ad183616782ef0942355c309826d0dca1dd46f6860d218918e640e8638833b19cc0ce41e383c612fa19dc33b0719216e85c810d0212))))) (q (q (q (ReplayFast.packedGroup 6 0x164464440c3836a2322052c067096a003438b830b027e16247278e35041e0ae4005818880b7002c09b8189210a016c7554067896a003411983310e2e18c401f86c10a26019c76040a38e5e0c2c318806b0df60842033ce4f00d615ca030c8e321e62542027c679062d00e648f8039123500fe0a28854802324ac2d4892c801b057c008800d019e00fc5af830900c21bb201fc5b901490046006801102c212d40678f06802300340278011007e1bb409681310dda0b8c184887f0b9e16f439788ce809f05841df800c807f030c06486c102ad0046119813306621bb40ab80c30d81003668d8f81001a2194800400d82c200445c7813b009e3e0406784b5001a00fc0ba849b0b9216e430e874102b20e7412680670a6609da033c62700ce06b2027c4b50cfd00fe0068481014205845c78f81073e04ec38d849f009e098401f873f0a8612f2027c1610c062e3c0988f81019e004425a867d01420c240fb80a308c2040414e82170336149c8848441009d04060b080a308c2033c8398fb504b1028e39f83890a8612fa027d109009e028c6ed842b1b810036008800d171e0e5c7c084b1019e0c240a0817520020ae415582c1053a219428982570202161c7da41a1958a2e7c59e40b59b1a359c0dd81a11ba614fc6b9400d861200340678b8f00c304b40989001055621fa006c01102c212d433e8309019e2e3c7c0812d026201842e98fc3001a0ae4155829d159e2edc7878451071242246c680b5034e06cc6e98d731ace142474f40118c5e0b8c008823302660cc45f48e8f03a2064c360825e90c72bb45cf8aa88e7f127c1c4848109761cac396873f0eea1adc1f08863173e3d944fb45438e5a1adc3958775093e1cfc4318b9f0a8608ac45148638456163e2c78aec8e7f1cb435b872b0eea127c0e9857f0e7e24fa2bfcb9f093a247a2a1cabb1e6a2aaa267c47b04aa0fec7354389896a41d4221843b129608a451241d390c62492008c2e3061212d40678b8f09623e04800812d026204ec15c81d103a60a7443f80230a2600445db85bd0e8208441e985271f660e22041c08501050e5625d872b1bd21cb417d90c7198a1b2c7f5832d0a8614742f38431099e3b0c03883948a9f23a47aa896a87370b6c2a741c19c4e2c0a0d5c4811ec2051a05ac1ab038235cc7c68cf08123074405a839b012201e226fc9d1132e3d9c4e644dd89ba137c2bf4889872e2222469c2e3033d23466e1872c814b172405246198cca276a052c6190e5e02922cac35d1b75095e2dc82570b2923266778cb30866338a027ccd71a1e361467f804f1b2918662e485b90c32232243fcfc30ba60ae47f845958b2a185a2e9c87f1f8516fe16a8481029111862e985bf0e8105660a0815884bf0c240a08d6308c2097a467d0a7185523360c98d48919721cc87488f891931cbc61548c785b63ff2030c0611fa91a4e0e582e10d250efe25a8b78812f12541cb80bb016e025c1df802287af18c425783d690830b5c42047fb947a1fec51d480187522ec44a9880112891cfe23e88fb0e7e23067b08bb0802b0e8400a86b71bda2ec434488f8917f08744b247fb8ff628a245dc0ef02a11e76032879c910b3504441c4a111c63d8c4b24841939a0a8c4de4837927a24ec15189368ab30b642ac48019c360c522d4c8ed0b52249a3d4c2d90f511f8e03d88928f7f259c22489608ea712844e8472988fe11ec4e047018ed21dc46f4869902a21ac458845b3894616cc494464585c220022acc4a31eb23e3c25d85590e59043e044810f028d15c62b889a48c1f2bbc18a8afe8b17012452045598d6e03ba26cc5c317910b3e251812b062901260028221009213644ba8a79059e0b6c307854f863a001a21ac23313590b3e240843512ea05942a782cf0ab20bec2508e2716aa12f42ef872b1bd23fac0918201149a415c523454f88760bec7138f59198a048c2ef8201149a19cc41b44358902153c4bc8a7d0ce60c8482b88b718de157c5358a6502ca10d40e189090876293c094858a8a9f153c4ba81650c8a29e44ef83a90e020f6c442890314ce0f8c13d8a5c8c8b0594322470185b2128c23f84bd0e561cb439486b71bda2924439868903b60362322c2db13be10ec46045e9908222122acc7e3116e29da2a7c16512ea240c53b84810946067445b845b08be1f8c7af84bd13c6145e7ab872a89b301240c08004859f241c82b8900830319b42ac4049809200143228883030222ec1708637096a19fc3808a668303220c11080050092191445f8823059e0b8423f860b0f7e25e425088c712e204742e589ad2196032c67a82b9046e25b483e8b830ea606047e885510a8613f437185750a9e1dd412690c50a2e17a426c48c78942230e21d86dc917f0b844b788bf14a6172c67a90da917f0b8412a90db063a1cb2441c005009208844ba888314ad22ee21d88bc910711fc441843b14ce2a4c3748a49059e128c094828d0a6d220e1768f59024604a42118a488dbb0b8445d4645800a05d40248a5708fe299c12a872d0d6e37b4441832513bd012600282210092191453b412b89020bb4251872b0e5a37a435b812a8c8b191424089750946295c53c860f0eae041c6ef86b50d6e37a43ba872d09822e8421784ba8c1f389c524412b8982054c0958dde809300140ba8221000a25d40248a7682571b7485a404994ae) (q (ReplayFast.packedGroup 6 0x3d6439686b7065a04ac077419b8192020c47a81651415036651a80c981b20324240800d033609640d9872d1716274212cc00d01b2066c04188e3001a0ea428289b48337036400689ce8013128c25d872d0e563d647c7832d0db2012c00440d984b203242408083129e2cd40b284a309761cb435b90e9010e43243958de903ee042c06c8225033609da06cc4a309761cb435b90e905aa1cac13781d7169e401c06c8ad284ef2c24435815884df128c25d872d0d6e2ec43958de904de1304091842317ce2b4a137c1650a0a2baa12cc0c90902128c25d872d036737b416b863d0d6e0c92064c1b30191083e034826f0e023cea0d9c083041e097c12c843b036507660778fea83672bbc59b80d503b206cc560420f81060594107425984b2097e21d8b3484b30ea4107850504a710ec58e421588762b92107c43b1281066e0b283be8107083c04184a30902066c25d872d0e560e1c10a8253046609641818f231421096611982db05fe095e18e8f231479094e25184bb0e5608d66f48be713f9085e27e8394842b020c1c3820f094612040cd84bb0e5637a40698001096a2f9c7438c1113e9083e04184a31ec6066e069819b0106083c1c3821508763a1c5034215870e10ec5038a29144e389c1cd89f8841f020c0dd8e87010606ec2408f550d6e1cb435a8de917ce095459b8007158106ee1c388b2836708cc154408381a6020c064c00d016b10ec4de40838002003406481b51ec6128474389d080cf13147b6404f894612ec396862b05b20a8c196855880730efc4b54001809e000401c811d1fd217448548260807312d401c80671296110c033c039009e000431782e30366003424080670106128c25d872b0e5a37a43ba86b7016905667f5806d0d9502d65f388eb123e2ec48798919124613743348ee30169020e47288d90fe60a4447486691b19019e01c804f000218bc17181b3001a020c24084a309761cac6f4806717ce089448b40838072003485240398106013c000862f05c606cc01c8443022a04867b286b51bd22f9c56840398072020e04184a31ec6020c02780010c5e0b8c0d9800d00ce048424089ff05e64282090cb750e5637a43ba8be721e63fbc501406780ce2dd439581211bd22f9c4ff412189461cac6f48be705324262041c1b5093e3d8a000c1bb03360484240800102b20034220844312a6239449589330752020c49d891f04f604a41ed837a8243066c08e80010376083c0648083195e167c2218e250f0a048456b420f8376066c08e8001001a32bc2cf84431c4a274a0ddc19b023a00040dd80c9010632bc2cf81c9888628e44ff859d0e6906ee000800d0886259a0cdc001032b10ec2218b32822b10ec2218a2481070b6c0ca804e8073003411387be8003020c0ac804f001a08fc2408039080a04740dd84a309761cb435b811505b63f8c119819b0f6623e449088cb0b7e0bcc03f80871eb23e3c09280011f29066e11f811d05b63f8c1198481094612ec3968ded080a066c24088eb0f060bcc2ac41158902128c25d872d1bda1adc496811503a506ee24088e711aa0ea446f8189034f1cb45ba41899bda045679d87f68073020c2408159009e00340fb818905b6069c25184bb0e5a1ccc35b88cb00721ecc47c89450b7e021c08581071fc608cc49082f31eb201b47c740398946120435b88cb00f637b431582d90e7a2c44344822d0466041c2a88115037620040ed88370dbe0f0417983db007106ee4798efb11ed069e006808311c5062600884a311b5020e0c4811d02b2013c00681a705b63f8c11981bb0946020c7b184a3147228042408f6705220bcc25d8a3d1f1e1cac05386d51c9e16242ef84868337055c8754083894611fc25d872d023a0b6c7f1823305720bfc04182f31f1e029c7c840839bda1adc43987350336020a0ddc00d0376089c4b441bb831204740da8caf0b3e38920dac00d12c9069e240895b0946069c7b184a309761cb46f686b71c761cd4502819b8b3e1fda0c4c1590312128c0cd81a7009e120425d872b1bd21dd439686b70f0a128c5f390f30e8e18c40da8f63140106d616d81b3846602947f141a79ec6283a0cdc1890946120425d872d1bda0564027819b034e0b6c7f3848105e63e3c053826705fe0ae47c840ab815607220d3c2ff05b6128c24084bb0e5a37b43958f630946069c1198f231fc61fec31880a4834f27e477d89fe83373d8c5038efb141906561198fe683130034394849f09761cb435b8ded031227045ca89688313127c00689bd10823bec4b34159861e03220abc59f195d04de4538d6a80cf127c4ad8067090212ec3958de917ce2aac451891682332aac55a847b0c262d62061c2f3025217942298f5880cf019c176849f02523d6429b847b059608ac479406784560894475405b825214da027c4b5001a016c027862f0e2e029409c8119023a019c30181370185016e25a800d0e2e013c0b5805b05fe18bc11983311e563b0428a85130b7a330403586fa809f12d4006871700ce032417f804e826f2cec6a0843b0886389c5614115976e085413041018b3e421a061ccd101863b34129405b827e002c0c482b1046a016a064c4b5001a05aa052c233066200fc3604067801a12d40338fef02d5019e03384b5001a1c5c18583bf014a045408c85dd0b12393c3d18ef50ba6084415c819509c2) (ReplayFast.packedGroup 6 0x1aac1008407219214b40838d490ded048611f800100920bdc240811520f223dc3e588fb080e13fa01cc481047e000424f8221009200e46a0888516ea1cb435b854f00fe098c7b1809191b61f24855407f800208844b240398902127c17b800d006a00fc22187cb00722b5424c821b050a426201fc121123d00e6240849f088643bc7b1872d20ee246201ac481096a04a40618f590242252a006c2f7022a41e47ac812911d5000601a8175006a01fc0068481000200e401f89d30752127c4db81890e5a1e4c25e8417136100fe01a80390002120403f800d139e0ea44da818906fd00e6000803f09020c3c03f800d12d2259c3068038800300fc01a80471fd218fc2e882e3092e18bc000830f023a12d4048426384c608a44724263893e120422190ef1ec61ccc27188d8807f01fc006800101a600fa11ac9cd093e110c7b188e280ff00d40ba807e82af110c59541138ed21dc46f48699066103be35b831681732c140618ab280ff00d411f807f0172011c07782cd080a1204089811f02ae114208fd0ef1695044e166872d0e661adc34d8451215a0a645a540ef89020b3417684a3047e047420280ef195e167c089863b02ae0e243b44113a1de28e2077c481059a0bb4251872b0e5a1ccc6f486b70d3613040a980ef215a0a6451c40b980fe089403f823f006a02e416682ed094610142408a35052213040a9815701df0bb4251831701de09b43fc40b9806a09fc0b2811d096a18bc24b82e30ba218fc7f480918d020c2c210841f176e1434232847107fa424c131872f0cc63f6413a856f0ffe024408f80b90f8d01fe01a827f02ca128c03f8233008e0c0c2408a0b022612f425d82cb07b622bc16787690ee23c8c34c83db176209ec1df8aec822700d413f816500fe08cc02383030e563c8c1df823480ff00d413f816509460a74240807f058212f425d82cb07b622bc1d4827b21de2ba203fc4b504fe059401a863f0d023fa42e882e3092e0a74251811d00fe12ec4578421083e0f9c5db847107fa014c84985ff1c9d01fe39686b70e5637a42518405047e0b540a58149010e01fc147815302a2012c07d81130d5a1344094883a88a311fc17684a301aa0e2618b881a82af047435f877302ae4232198c151062f37a43158153013e03ba167c2d70e42104457342cba1de2c12160c72b1bd20ade5f38aae855304a4559429d941a030c4fa42919bd21b8c166829104da28ca148ca39017e2802147c2f3155d09fe01a8175000109f68778a3284df120432c40c38886030a130c443146508d625a8679118e2c0a0d6c99b173e275a085cab501470bcc713812910ce2bd2041c25515dd01862c08b04806b003401a89650106028c13780830146042c0308035033703a421d8e2713f103a621d8a28819310ec50340a380c200d408a40618106018408584a3090212ec395803504690186251848109761cb435b803501060b8c0308f5b1bbe029c08380c901d208cc1988f2b1d82144c2de80a281d30e1c01a81f701d21f9c4fc82cf13fd03a61c387330d3602fc51287f902550326251848109761cb435b8ddf216a00b43958de9098203ec0838123070e07dc074819b019103a616687330d3602fc3a28a3a8193280c3f3815880c3128c24084bb0e5600d403080c904660c0c79182611421032613090d11421018601a80830192282a01ac00d00c212040418035016a0034085826f093e12ec395877513a202965cf8996807f26940b288e2806b00340308d4104fa0c3c00680610902020c171862f096a0a3c34084df04660c0c0528f2b007e3b0428985bd006a064c64e8616806b08cc198830304fe03a47098023006a06b2147c27d001a01842408083051e265c15b89cd21de1cb435b8bb113690a3e00689cd05d20a3c24f880e84fb00340308d41001a0184240808305220aa416084a11ec612ec395872d0e221adc5d8827d11c205944d0427d801a0a74250830304660b8c25a800102ca1a044cf864d0932157430a819304fa048c7a242c1801a2742154c08300c20034240829109bd0a764d3816511c90a4600680c91349066e11983031e563b4c466827c82170b8c31780a50ead018611284a3010601840858aef02ca22dc4a084791639042e1308aee80c3066c04180610876042a13bc5350c49042e16a848109463d8c25d872d0d6e43a48648bb1010e041c0858757094612ec3958de90e5a07dc13b8165052218b417d832d02b10a4625184bb0e5637a45f38ab484ef09dc45b892f0f32056213bc93f0f3e0562030c06120ea09860b2800080c3066c251800d1ec601844a6816515fd0186240806102ca2c0c0e9c2fb0f950186251848109761cac3ba8f6300c1066e112808304de128c0cd826103a63d8a137c30b0cca171401985b50c32116c33084250c510986130816515dd098606489268337128c041819b1ec63de40e9c0c920e9066e0418f790106066c0b284a30c1e1cb435b872b1bd2020c0cd816503a641fc15b8be71561074e39686b71762059457382b70ada2aba0cdc19b036b1adc458419b89020c2c8648bb1020e066c33285c5006616d430c8c8504c2116c492850f08e5066e06481d312560adc2b68916819319a446340838192020c0da40d982160562041c0d90192020c24081f7047e066c0d982598876288a0d9c2ed05b218ac25184bb1eb6))) (q (q (ReplayFast.packedGroup 6 0x46419983e90a6a0e3208ccb8f019e0c240a084b10f0e06dc16281d10e36046407441218e561ccc3ba869b173e1c4c49741158886110449940fd81fa13fa062c14109621e1c31785c3065e03a406281210e120a9c15985011cba20b408a83b908421d9409e846f20e613d402e41218c5e12c40a085c301d2031409c871b084204541558765076e176208ace5d076a20b207ec14109621e1c0b080cf1f0203f433f81150233171c3a08fb2822b2f2435940fd9f022e3c0678397096212540a0862f0b8603a4210871b067a0e7c1db83d481d3046c19f84208193110458940b195a6415c557407f850e197201cc06906660fd41c24035807200d401c815f128208a451140539fba1adc396844908aa104a01cc039093e10ec12a872d0d6e3f747b1803f800227b201cc15f04aa1cb435b80011fba243a01ac16115dd00ce0da8fdc80232e7c6f08712801b0fb404b800982860ffc1eb4001890208fc000800d00120884019400d82ca0b6c006903d05b608fc00080490022071c004800d044200e401a89ad139e08b431582d713a20be435e88e2806b000401a843b001208844de40358002127c25d872d0d6e002411088830a9d00ce2b88048802301fc004c481002200cc05880330012004411f800100920bdc006849f1eb212ec0918423023100ce0298009802200cc11f8001009200d401f8267001202c611f80010876012410d800d02ea2bba043c1b90aae0e52004c49f0976086c3968ded0d6e1cac17b8f59024e3e3c05880af038e3f1c402816f010e0324584862b0e6a168400440c985ee3d640938f8f015e18b40908f6e807f08fc00080490066004401a803f08760524006403f85ee3d64094821b156a03f45594035802200cc11f800d0002012401a80c90876059416d8233135a00fc4a2839b128d032617e823305b608fc024849f20f212ec395872d1e46059418e8956806b08fc000803508760b6c0088033001a012406489ad045a05940e382f701d218ac16b868f0d862f9c716891c81d300fc85d8ad2819300fc0b28940806b0044019823f0002012417b90791eb204a40b2892101fa248a008c23f0002012417b800d002200d421181231eb203a410f8175019103a616d8868806b003408a801101d208fc000804905ee00d450540e9846600cc00682db135a05fc5ba825501d20e6c513417f85fa0b6c119872b04ae1cb2008c23f000201240068011022b05d412c405383020032008c2f7002100ce240823f00020124006803900a6045421d803302fe011c10d8aee8067171417186650e3a00cc30c862908b6109433082b121823fc4766417f80a608fc0008049001a00e408a843b029305d410d80a31555045617b849f1eb212ec094872b0e5a1dd435b821b21922ec4083875711522aa43cb8ab480a7014c21d8115008e288a08ac0530876003408a88d314450456029800d02ea066a029c23f0002127c25d872d0d6e012417b8f59025200e400689fd0eae041c6ef8a0a807300340ce846308b622dc33983210b8a18bc311862902fe109419180530ade13bc2a688290c11003601c823f000208840068049043626940b280010442003411a803980fe003611f80010292110c08a80390092003410082630392086c13642638886098a136c8af07522254574426384362c12100c2610293120411f8001093e12ec39686b700920bdc7ac81270e563e3c05880af022a00e400684050292086c0b7cfc7062e4324874886b02dd052617b823f1f8e0c5c0a4814b0ffa05ba08cc21b058104560b28039001a08fc00081150886120416d804905ee0474202849f023233d42cf81c914720b6408987348233110c08c81c9807e253208cc443090211040e488f7142e167c3d88bc9143904562408165047e000424f84bb0e5a37b402482f720f20b6c0068039080a045467a859f023243ac4a7411991f21e0c2ac411585ee3d64094907912421e442ac4039801a174408e8cae801b08fc0008221001a01241008570801b003411f8001009200e408c803905aa08fc0008049022a00342408b750e5a1adc6f6821b02ca0c9431e8b00822b08fc000804900720454100821b20e908060b2800c8243179c004411585c608fc08a8039090200045ba872d0d6e432408386f70b7a167c1198513001a012417b8f5902460594874807b04361cac3ba8f8f014e06240908307050213dc25787cf073a0f62090caef02420c9c2674189a1e62bfa090c58f0932410a08ac039001a08fc0008049022a0466221843b02ca086c5784115807208fc000804905ee00342408f8f16ea3d64053872d02521adc5d8821b02ca2aa408c84af073100e611f800d000201240b2821f141500d61e78a3680233d6409489fc801b000424f8221007200346a0807f05aa3d8c47288e10546239a006c039090208fc000849f00920bdc0068233006a00fc7b88b751eb21cb409186b72192086c083801105b61d3a01fc5b11c5900d6240811516ea41e439688f311ee3d3c47c400d85ee12040068481006a00fc56980918886013a01cc481047e000424f8221009200e46a0888516ea1cb435b854f00fe3d8c10d80908073000411084b502d6048411f8001009200e411982fd0312101c25a8201043a252a100c48116ea41e43958f2312a9062611f800100920bdc240844321de3d6439681230d6e) (ReplayFast.packedGroup 6 0xfc0159057046904c6116802b0902238c4d783e30882078a01fc131007e288a055cde905f61b2c05586d882930f847ae41218292048201fc131034600fc12bc2d104ad068e015896502630004098826d04c62a640d184811eca1afc59a8b330ee61baa0d1c13104c600ac00689bd09460a047af83e1095e068c58e4281805604c44de826309462cdc7b28f6304ff06d435a426d826208b4006802b128226f42518f651ec61ad46f481b510622cdc7438a6684c704c4116894084c31dd4879425980a6273212bc43b047b11ec0888200826310ec098423991ae07244864131826208b4000849f1ec6243a116c1650019080625188d10975075e8188ec483a3165c4ea41c9894611f44604105820a2bba0e0c47d097a0f8447a40a1894202820b9c49f02e5067617589768303273c4de80bb130905ce2218704811b18b4176825507f610ec39586fd079e3d6c86385d51eb20e441c9804b0a3a0232096c1b50dc5041605d8b00818f15242bd86cd0ea102ee2638254816f26fc378898081430bbc0b9403988ea028201acaf300a62c12006c0350072029c015800d020a03044d284a314ae0bdc0a986c30d6e0672006c035007200ac000800d141626945468b01094640ac57780b712523d7c1ed83e304f62b7205bc495012e04bc00481c1155d003624080350072029c01580011416269454684a3016e2bbc00689290b663d8c52b8441088603340638add15fe11bc26c40b79fba014c35a8aff1bd21e5c3658b02801b126400680b6812f0fb404b40b7814e02ec05b80c107da04b423781c3012e3e3c1ff8181115d071e25184810e6212f417b872d0d6e067a0e1c2fb05ee296a0cfc58b1fba294a096c3ed016e02ec04b846f06660ffc7144035805612d40b58039014e04b40cf80c109460bb40a986c31bd21b8c0e186b70902420401f85991fba43c40e38a231466125c35b8ddf020e120485a85c3006a107c1fc8a1b146e0e947b641c38d6e2ec410d8a60833f128c05382ed02a61b0c6f486e30d8e03040cf80c105da128c05381531bd21b8c361803f0b3243c40e381c31465071e44089e08387128c05382ed02a61b0c35b8481210200fc7ee8ddf020e0f6c511809707fe06020cfc4810d6e42d417682cd215a377c0cf821b03ae162c7ee90f104820a943168db114ee299c3108a78825f04bc11c419f890220d20c4cfdd138104361f08118820b282c4d284a312521d347af4039805612d401c816a80ff0ba403f40878c5a110404340ffa102080c85f40f38902377c85a810700f603e403180650276008c11c83ff020a0ac415c8fc2807303fc09684a3021a00e45058a5715ce120417b83a917622c0435a86b71bd21dd439681510976110c5f3842f15fe2abc5d087e5160500d60cf82a7006900e607f80f3007203cc24a83a1021a04b425180ff01a6120425d872b0e5a37a435b8ded038616fc874810700f60fb442985190aa22f9c3448aaf160215742fe84a309761cac3ba8b030e7606040c441c38946120425d872d0d6e00043f489e513b2144485c82f7005a3e3c7ac80af815e14e2086c12d01fe03cc0868a0b00722b9c1d48bb116021ad46f4877508862bfc7bc81a7160500e6220803915b90436240812d094603fc25d872d0d6e04340ceca0b17622b9a086c50501a603fc09681f70902128c25d872d0d6e1cac6f48001151a218458185112172043408481588303170c3b3417588ca11c41ea412d8056269407fc17501fe089400089ed059a0bb42208a1500d20a4c15e40c98886032207fc17509020bb4251818105920a4c0b940f3833a2bbc21d80f3033a120401580fe81e706740158aef0876120400080f315de128c25d872d0d6e00047ee8a8c81ff269425184bb0e5a1adc00080ff025906d66f48775034f0de47f540f393421f1407986b71ea61cb43f8407f859a08bc03f405b850e016a0cec181044a00cc511419b88762a620c0c001044a27b20bac02b10f104c67ee86b7034d04b67ee89e481ff2ec42df8ae502222a1a079c97d134240ac02989a90f2e269a067c07b0a21028682583030c86008a015c161005500d633285c30f1e0b1c28684208057057c25a8001006a00ac0ba84ff1c9e16242ee80cf1f022e3c05080ff026204b41cf802301e61a0c0c08ba907a5060624b833920e61072079c30d0c62050433280f30be217d417384210682185a079c0f30e1e30aa0bac16102e905fe0a084b30f0e0c340bf85c70b5e0b1a0bfc141092a0f5c1ff830d0d2e03a4342417580563f7c0af84fe81e71c3c079416f9e1e38a20aec495083e10841ff833f02b9052647d83e1144104de38989228243120400088fb144227cc08cc4890979040623f849f08820f0c08084b6818b24b40088920805700ac24f815f000203140b080fd023221dc1f08f5f13d9046650d822915cd03f65948a3703863d7a062c15f000205844a8890f11ea24a4008821b123a346c481402b82c200ac07e80c513fa08a455740c582be031207ec1610056057c48e80c59a3613fa015c49f02be058401580c501fa046409b844315fd04661688481093e0ba414381730452098207ec481024243bc4aa8011125503160af8161006a12d407e402b8282057c25880350f0e099c0008221171e04b411e80c50056243a062cb8f02760c240a084b10f0e058406282e71ac6)) (q (ReplayFast.packedGroup 6 0x3bfc83d86b710b503be07786e483ab075c002c061001a3cc40b281d503c6001410f8afe83c7075457f81e303aa2a8410b8b4b0f5a1e4a10bc1e3094607540308481001a08e4223821715a21c4c29286e7046a422a11cc1e305da0b3425181d500c2003411e880f050e2b4410bc1c91665078e0ea815f13990756240844d03aa08fc002821703c60bdc027821f1601085e2268061090200340f180c305ee3d64091821f030b061455741e382be087c4d241d5889a057c0f181d5042e2a34240844d094612ec3968ded0471085e24084a309761ccc34d82cd1efa0bb414a804f154507564d289cf104207544c241e3889a085c0f1826301862aba131c481094612ec399869b059a3df405f82951505078e10b815f03c61ccc34d825d1349078e226800d097e0f740f1425d817e265a10bc061042e0974546800d00a60724577425d8902113425184bb0e661a6c11dc2cd1149085e0af898500c2003402981c913790676399869b0e5a37b46ff819d21e101860b28061162e01845898061107a2b720ebc15f135d01860b28061169a01840af844d1606274425188b880c3059403040218942120401040ff894212040eb406181fe0184006815f0942120457f89cd059a085c06484ba842f1cac3a28ef315a1018607f844d094200340af84811ece12ec395872d0e6637b434d821700c208ec17d8ef3009e2b4a11dc9a50c1a273a10bc481094200340af84bb0e661a6c395877521e6269426f902f055e261207fc16501fd010624b841f0082106a0f1c525136903fe10b8b4d042e03fc006844d02be2c0c24088230476078c0278b4e8477208c14a81d5101e128c4e7421781fe085c0af8aff139a120453a80c901f9085e2508481089a12ec395823b02be162c43d82168477113424084a109761ccc34d872d1bda40bc11ccdff160103fe07f8b4d001a12d4340874901fe05bc22684bf0e661a6c0af822d96060b34411823a81ff003425a86810e9208b40af82350902273457f80ff14e908d61ee8b24845b1284240844d02be12ec395877521e6085e25084bb0e561dd424e89a483c7127c0f141f9888203f20f9c9d71dba262a030c15f089a37fc0308b090f1a275a030c00d02be120481780611de626a20f1c9d70dba262a030d02f00c107568788def1e99022e047808a839f17dc403857d0b061e0475f827682ef0a4c0bb4185860e061434f41cd8182072c1708099039a1fd407c874100d216e435941cd81820fb41e941c985ca125c345887105ca204a0c2c74b039e097204ac631061602547368185109e15442b280df008a37ca0e1c2330a260bd20e0ced903e506a61818f5082df20cc594402b8e4e00aa087c483021d002624a800882630bb40e14095812a1a4a002c23f0009049e0a081a8810f075404341038206166a090c0930399012611f8048811f023c18d40fd85d60f3a040c2f103f100ae15c8274802b0f847ae8e3a801b00ac043822d001a00044b284a301fa070439686b7002a38ec04040fd810e03f450d408183ba27c201fc12701010036043800d007e03f40159057092e0a14116816f0946048409882fb09021f2c4174131810e08b4006803f092e0a1407e802b02de415c24084a3097a1cb435b872b0eea0484000813102f2078c0ee89ee82df00044ac895f12d621dc46a4131944205e450e40fd81fa04c401f8087142a0fa413d8a34823f0ccc85c8511020e01ec08f8bc90a1605ba0c6c3db097a1cb435b8ded031903f6043803f001a12541429057090200ac13e872b0eea1cb400081310d6e03f40e441e391f643cc47b41c992b225740c3c7e30a2104c60988481010e00043c9872d1bda061c51a8eeb1465061e3c9872b0eea04c401f849500560034043828501fa2592098c481074200ac006803f010e000482b817d093e11043c9872d1bda04c451a862b05b218f431d8217146d04c66f686b7092a25644b4813110120eb40c38d4a82632564790896881fb28cc8798a36810f04c425180fd010e08d40f1822d000200ac098808701fa098c22181c904721bc449e426392a60ea449d41e3845a003401f8087026203f424b82850946078c11acf5f1ec6110c34341e38902254417d87cb105e078a08fcbc91fae0ff42eb4087890203f401f8087046a0fa4449827b00f643a435b872d023d08d601f84950262120407e808709460034142889300f643a435a86b70e5a12ec87781b51699078e24084a3097a1cb435b8bb1164903f6006803f02fa03f20c6c6af101103f6098803f001a415c04384a3045a06340f18f651ebe3d8c35a83db04f606d407e41e3826200fc043800d20ae08b40c683a91272068e1f4827a831b128c4a78f651ec609fc5a7417d8cda186a043c131094608b4043817d126203247b1417d810e04c4006817d1eca1ad46f4883109463d8c52e8e87036a2c5a0c3c18d0d5d05f61168931010f04c411684a3000205f404385ef0902243c4a6844d0d2a37fa043c17d026208b4006800109460ea42f782d50902243c22080870f262544396866d1e4236320bec131094617bc11681a3129e00fc24b800d05be04c425185ef045a00040c3890f0a7a04c425185ef045a05f44a641a38262128c2f7803f001a415c116894e82fb05f429782971a9904c601f802b045a04c40d188e3139e1d8c1d48551111226d20d1c22d001a) (ReplayFast.packedGroup 6 0x1bf209fcaa305c2172c67a864915a503ce03482ed059a128c002813f0c5613e426a86c309ca03cc0a9413f969e12bc44b81cf15a5025603480950b1504e600180d30016087c251848114ee025c26a81b50975046e42b80fb152e0bb45858b27030a1e4a07dc2ed059a128c1ee8b15152a297431584f909aa1b0c3728153215a03ce0fd81e50db100be00584a30902034c25e802f043e062a017c0050946120425e80f30e5a0bb442b819d005e2a8a005c00b043e03ea08bc293154903ee2c5803314cd002e006800505ca39742af80fb07b60a7c00580690117070c08d8117011604e41e98f9d1071002e006800505ca170c1ed829f029a05bc02083ff0e76022c0538065023623c409f81bd0bbe002c3128f891d6903ee251848101a6420425e872b0e5a37a435b84c1216a377c07d802d043e2054036418b8e5a1adc6ef858b012e044453440f7887a13a42ed40f38e561cb46f486b70982062c6ef40978e5a1adc6ef872b1bd213046f682ed059a128c24081850e6a025c2068316812f0bb42408185036501e600681cb000a128c2409081097a029c395872d1bd21adc26090b51bbe048c03d8107027e121403280f7012e01e4079409788da117c1a390ca801312bc04c83ed092a41ac00485190ac2025c2758ea90b061f3c32d82bb0655070e2e184970842107c19c83ff01161cea001c15f000626920c4c1cb05ca170c37784971cba181402086410b0e41ca001c00d000a075c0608f31039612d40f4800301bf026429283ed0cfe03e40e6806300ca01a409d813d0d660f143548ed51abe07ac22e800e800707a40eb80df090201a406083f101f201ec85a86bf0ee600340e5815f0006273c82989bd205615444c28de31dae0e12001c48100d20034798884500060a344cb40df801a075c798815f0ea6003400281d702be07540f480c11e62072c24084b5097a1cb435b90b500f6037c33f818903e60bbc3a18b550aea177c1088e2b054e07ac726862683131cb435b81c30311037e240800d000a057c0ea84bd0e5a1adc6ef8107216a01ec06081cb05ca21143fa81f103fe037c38141ff930a1ccc34d872d0d6e3f74389899283d3003400281d701823cc425a81e9013214941f68495112619fc28c86b30b6e22420f4c49f096a003400281d701823cc40af8481042601a41f880f900f642d435b86e503d219fc0ff889b130907fe4e8829306dd07a6240806901820fc407c807b216a1ad43ba800d1e62057c00282e5108a000c72e87d503d23dfc1e982930aea07fc4c54213801a072c002848103aa12f439686b7033a377c08381bd139d075e0af81d71349083617089ac83cb09041218e6083af057c10f897483ab26d41ee89ae83a700341728e5d0b860b34395872d0e661adc34d8ddf0622041c1238241049606f40e281e518061b620e1c15f205626f20cec00d0d6e37b474b819d1bbd06f617285c30c0a10820cec7350de62ff2030c6451309013e56e8b010fbe2bba017c2cd0e661a6c3d74005890200340028069009e00bc03083f11e62030407c816500f60f4c2ba8aff216a1ad43ba8f11169904be0e18aa0812b0bb414984e480c30594006804f1e6201845818095005d0186017800500d2018204ac48103a50186176829909c900be0b2815f139a00340278f31001a013c0af802f00c226a4097897d05c2001403489ab012a26347778e0d0ef102560de805680c30034027815f025e00bc4be84b5012a0abc7a989ab131a3bbc3be86e1081e0c544d0402f801a013c79881d5025e0034027815f09020184170819d05c2072c02b802f042603c20eac00d009e3cc4006804f02be00140348481108a40cc001419d833a02fc4ce860d1335067637186e50eea38340f98eef133504be0af89a5009e0034798819d00a60034027815f03960014034848103aa075c181812f07e2030407c820d032210220ebc2d10faa223c4eb8639133507564e1860d13810676006804f1e620034027829502be0014034848100070fc4060884501f21f54001404f82ca013c57f821f0339070e5928b4b04f640ac599419d809e29d20c2c2d10e5a3024399404f82ca12040ea81d721de1cb435b819d0b160bdc2218f5902463e3c053804f01860034170800507e2128c10b8069096a03e403d90b50356041c0c2868303860aa20c2c48121de1cb435b807b216a061400641d783aa06742c582f7000a0fc40348481088643bc7c7872d014e1adc07c807b216a2a320eac165033a057c0eb89a4833b0674002821703aa0bdc1164201890208043588f58845b00141f880690902110c8778f8f0e5a029c35b80cf01f107560ea81650459075603481d4845b014c0068a5301861bc452181c914b1075617681d4833b0594029821702be0b44240800d033a43bc399869b046a08b44d2423592de25c40e4825c845b0bac0b9419d8902057c87786f1033a26a210bc165042e04c40a684810f9643bc399869b0459085e10b815f0b1608d441182f9135508d60af84810f96274210bc235047a085c17c8238847b057c411423982be25ba11ac2d109021f2c0b9821782be26aa0eac29509c901864c4860d1315001600680611e6200145898165000a075456e81d7843e162a0eac1d5000a034c0eb8add03aa0bdc0f1c2d1090205ca0ebc2d1094612044058a5105da1e3414a86e50a6e)))) (q (q (q (ReplayFast.packedGroup 6 0x128c2408845003e0fc408582fb116612ec863872b0aea063a00fc00d0012211417280c11e62003c0e581f70016000c251848101a601e40e084bd0e5a1adc00f802f15c62bd4861886f15da2ad4194810f06f60494688806d1b4203d4680402f800a171400680090006128c24084bd0e561dd46f481cb05f62d5401084c30bbe43047268624803f000c2518481001600340048079097a1cb435b88451e62003c0fb80d30f6a1f0c00f87e1014629fa00fc72d0d6e1cac6f4848110b22b945448511217204240448158802f072c2518481097a0084425872c801f0034004800b00063cc4060800f00d20fc407c807b002e21cc58186b51bd23bcc15b401780162c0400680091e62002c581800d00122114002800b0006389c058400f801a001400480c11e62072c25a81b7005e026400f8495072e0fb4835867f1abe14640ba80f9039a0cfc031813d201604ec00783c48013002c00184a30902021c06980170742002401f804b116612ea01fc003001600fc0348009001a005c29283ed0132120452c90d305ee08647c7403f801a005c00483a10016000c2518481010e034c020803f00970b6431584a30e561cb46f486b7033e2c4443982f7005a027c0a880af02a501062928b00807f1c3425d4009801a005c0058003000a40b41f6800920d6154458184a300ba1da43448b0080330f0c2cf85c70f021cd423a87690c4e149c3e94017801600fc041800d000a006401f8003001601a4025804100ca0b0425783f1011e01a42fb8647100e1ba42be8583002e04d470580230bf60c4c29a833a802f0a0c2428017033101960988b0915ea0b6421d820080970034002800b053e2c0c020c03f00320fc4005800300821cac04140419bd21dd402086ca807f001400c800b0006128c240800d009600fc5818139058212f458082b70d8613e4573403f853e00fa025c019001600140068651007e012c580404f9c4e2aa2025c00305f6194400284a3096a083c2ef8e931742048c3bc85ad090900fe1f8806905ca39742af808a8033002c03c80030946002c017803f009637a415b803f003200bc00280030016128c581804f095e1ba4546403f8032002c002800d053e2c0a00cc019005e002c00184a3007e0f6c02e804b89021cac0328215097500fe00c800305f600bc00584a3090212f40e38b550e861cac396851d1bd21adc6f68feb00962c045738861007d0066005801900f32b9c1ee8adc803300bc00580030946120425e872b0eea22a400184a3090212f43958de91fd60bec5aa800d05ca002c00c81c115de2b9c56e8447065210cc6cd402f800a000c005802f10ae128c2408ae716022b7454683dd097a1cb435b8ded1e422c4439a83ad020e167c22084210de6352a032c4810e5612f426a83dd15c1017617d8de90eea054c020c8991e2100be00682e5053e170c020846508da2c0c56e85170f25002e0018005001a12d40058f31018200bc02e80990a4a0fb407c867f00ca01a40e686b30d5203dc2b383c080bb003400280c11e620bb4240805d00d20fc427280f900f642d435a877500f20b0c779811680f30f4c646886c80bb01e400680051e62128c02e82c3011a02540b78b4f162e1f7c5524095801a001416184a300663bcc55184d5152d0236251800d163a2cdc4248b3480f30034422805d801a3cc40fb82cd09461204069805d00f205bc462812b097901e624080d300f2389c55e40798946023202ec4a315822c745868b370e8a1f32017c00d000a002c0608f310396023c00184b5005e0264292839707da125444980f90cfe14646af81b7027604f40318065039a1ae40ba8023001f003c0f5402f801a0304798808f05da1204017806907e2139407c807b216a1ad46f487750982048c242846f07a601742ba81911e2221b2017c00d000a030479881f7094612040698189005e067404b87790d8612f425d81a702dd00be03c8b2707ba2c52005c003001600bc04a800500d2046c1a7800d0a4a0e842518481010e034c07e80fb07ca1c1c233875908760e8417682cd0c1604fc089873520a613f4269413f80d20fb404c83a105da409c44b8ac10e021cd4829859f0b561544753855b10a63b3c788854108ba0cd459b847503fa0c4a07ec06904be046a04ac02f001a002c1f683970a4a000c17684a3012a03f409f84af03161ea40a980a707a1062e0068525012a2c3444e82ed090211043c987ad0ab104fe59b870b205622f455240fd80060034002800b005e149404a812d090212d432888a1174a03f433f8ddf0e6a167c20683c3161904b62c5902b14cd03ee251848101a612f410f8096812b087c53b402f801a001400585250132000c2028009112641ac2a882ed059a128c240802f0d1205b41498112805f2c5453b81f9169d002e001800d001600bc04a80fb00d2046c129800d001600bc07d806902360bb4251848104be18ac27c84d50d86130438090530746062a08dc2ed059a080207dc0fb16162c9c58e902b088e22f454b40fb89460f7407d8b1511862c3204ac003005e002c002811b012a04b459481390c922af209cc4af039d04b600684b50ca219fc44d848114c22a5c59380f381fa04b44464095800a000c005802f02360d3c20282ed059a128c240800d02720254079813f0c5613e408984d50d861cb482984c102a612ec2a2818b8852) (ReplayFast.packedGroup 6 0x1cac12a86c30d6e37b442880791c4e0bdc78b808700020b845608b330e3e0c7459a408780020b8455e8b1d086a2c9203cc00100062ca459b8b17023a1bfc1998fd70d5e2d3a00dc00900920bdc000823f00062544713891d0466021c00d89410dfe083403c401b8006006c4a8408780062544713891d0466012417b800105c224e423e87cb129a26b44a0801b90320952004c0090116006c04383a1012a299c05180d714ed028e24082fb0f9629d4816800c812b0bec31684a308f610ec1fd8cc51f1e431c76185eb0152031a043c0af0037120404588310d8e1df405c8f11015a23c4361800920f2164c1f1801b07b615dc2bc862d0946021c00685e7084e1b6c1c780950ad240b461780c8812b0f6c6f6809515462a5416c8410812b0f6c6f686b705ee0e8405182d30c761a24196809481472c540678e66803741e441886c70efa3c442bb8579015a23c46f4872b0d8637b41d08087001a09540ca85e71532227400d8b3505a6028a00dc01b037502e6045800900062a9424088310d861adc00190790b260f8c58b81870163000c21d8b368117240c487808d0012389c045894f08fe0b4c05d891d128202c449482fd017211040d18930817318b417b84a3097618447c7872b040a1a92058c47f01e5022e17b84810f962534006902d00662502004c009011602bc53088770b1502be0018a788117000c418820b015a1b0c3638ded0efa022c23f8b29152e222c4788f1105a6021c2f385eb0aee028e31d863d012b16ac34e408b906237a439580ad0416022c4788b270bbe17b42f0825510a2003455e8b25163a2c2c172851f0b86125c75f861e8117082c0018b288013240c49c808b05ee0254251808d1c4e18ac487891d05a60bf400484d4812b087c494408b9206022c4a7894d043e24a482b890f04ae2502046c00312a1022e001808b121217a40bc408b89020bdc00187cb12a101e603c88e280db02fc4a6402b923a028c5574003800601b40008c730115000e002800d00da000c487802b070e31cc4c240818be6048438d402b800600ac5464079929e02044a6406d800a088403640038116000c03c401f830a12f2001c00d093e007c6398481011a02540bf8003002a1c52001c01f0056000c24f893912060bac0c284bd04de13e409c86e50e26247204ac02b0006003404680bb18e62504111812c811b003400f829f0056000c0a6887d10e901e6045802b001a007c14f807902fe041203cc02b000601e424f803480f300ac006801f053e2c0201ac47f12520054573401f800a00340368095006a0c6404a806d001a00ac00f8097090200d424b823f01121ccc34d871300f21d7c0468ad080f300d404487330d361c4c00f8078812f127c240892b021a2ba204ac095001a00d400f8e010b3e2ccc0ca878a812b007c24f8b33105e0654031409180662bc203cc1c9123d007e002801f011600d4048800d00f200d400f84970116025404b83e1039231cc41381e2812f08fc78482230e5a1ccc35b869b0e26025c04680a39e6a2af204bcf3514c1025601a801f00f20b240458481012a05ca046c1cb1ee60b94186814109ae023204ac1c918e61f6203cc01f011600d403c80918632003203cc02b00f21d34784872d0d6e0774573408d8d923fdc327405383ba2aa200fc0050886127c5b7872d0e661adc368869b00a6003487882a1052a0b2401a801f0ad238042cf825102f607bc03d84812169007e87882eb011631cc00f40538056014c577408b800a01b203cc02b125101b6015820680c31e944934035806a00ac1df403580da00d401580030de2127c23f807900c2088c00a8a6280f301b401a802b0006022c1118078811702ec378849f08fe24144a182eb030a12ec25e8417022901b601580350de22bfa01ac00d169600d4015829508861d7201ac02b006a2964639802b135202e401a8a59096a304201ac48100562c142218003125a41e44d4830d028243bc39686b70e561c4424f84b505a2052c01a81dd00f62bac24a881f07ae1a442ef83f90d06357c21c81230f3500ae002802a805f0c0403b8585103900ae006802f18e600bc00682dd1d0e393c2c4806d01661a84015825a8113127c877882f097901de0e582dd1c2a3f3c3f7406d83960b7431884af109a393c2c480cd016613b41a687bb00ee159c22b4061929e1bc44a6402f880e018200fc49f090217a400f8119005d01860b0800d00da018416e903d0b1601e63788a7480c301e4036800d05ba40f4041847f139a1bc403090ee8107127c23f80150b2641e41ed84430192065413d8b2480f301b4006800511c60bdc03c808106fa2532040c47f012101e600286f1017625340be894080db29dc00289cf129e120483c844308762d2c0be8b3480d3239c37888e480cb058446b406389723f7202ec5270505012e23a8626808325541398922807f0f844da401785a208fc0bd86b91ada005a017ca63087e297a00fc905087e240200bc24f2171003e4de80b50f162612005cbe702520b24143822f010100266f487750d4a054c1028f10800b0594001c005001a12d400481cb001e3cc406080df001a00240608f31001e002c00184a3090212d400f867f1606005c03483f101f201ec58088b30779005e00681cb00f2008400b82a715e62bac57081c1220d007e00680091e62003c0e5800b0006)) (q (ReplayFast.packedGroup 6 0x164818806080a72dd4395877500ce2e7c240872d0d6e42e40838ded001a002425a80871e421cd4205859f122e1084029833f02d61d9c23283ff0101021e5ba872b0eea019c5cf8ad280cf2dd439587751bd20034001806700b22b645f3806080cf12045ba872d0d6e42e408387330d3637b4168849f001a002425a80670e6a167c043872501421d9c074846507fe05ac040c08102b9028600180830e262afa043c003026e24ba033c00316121c4c56c405980120b7418f8b74808f021c0048303007600340e582dd093e058424082d116ea1cac3968de90d6e3834288807b1f9e1fd422c804701fe239c43b89b9014201da023c0091c2a0b740e587f5060607ac7e781e70df2029c2278003096a275c4ab87ab029e01dc02c81230b9900ee01d804700ce002417f800d039612045ba80ff0e561cb43ba86b7173e144403d8e150ad202a443b8161132102a60b088d880cf00ac01d8047001a019c5ba88770e561dd45cf80a31579019e00682e50942125c24084bb0e561cb43ba86b7173e245c85c82ef0baa15fc08385df0b8640b472e841f0c4a157c0e983fd0a69011e004803b0056003417281cb09022dd439686b70a2201ec02380668143064c3f54067801a12045ba872d0d6e42e4083872b05ca125c00184b50146019c43b80a103ea1a0432784210b82157c20f847507fa189436482770a4e2ed43798cba81430034051800903960b9418184970c9638842dd86c903264054045cd1b0456267a033c00d09022dd439686b7014642e408382e5092e12d403385c31cba1704210855f083e11d41fe86250d9209dc2938bb51a860fdc37983ca80cf00340048b750e56072c1728303092e000c25a86810c9638842dd86c903264054033828b1a362392033c0091a36236a020c1930b861e9c72e403b805600ec24080090006003424f8b750e5a1ccc35b869b0a2201ec03390571c2a15a402081dd165a2afc0618e16808301040b088e880cf000c05180830e262afc79a892280770024240802b001a0b940e58b750e5a1adc288807b0076011e70a8fcf0fea157c22c824d0326161c059403b801a2dd439686b70006028c04681dd165100ae004800300761204015808b094212ec395872d0e661dd435b869b05a214447ee8b9f00f6068400681b91e4215441b78e15155500ae01d84810116128425d872d0d6e3f74168804700ce00aa023c009001a072c24084a109761cb418182dd01fe38340b089c08057003401d84810116128425d872d0d6e3f741688ded0c5a0024133802b07422bcc0dc873509fa0e5468d8046811702d401dc481093e12ec39686b70056002400682e5039615a46f2851080670b7c00681cb206900ae240802b093e12ec39686b7007600cc164806785260282019c0090056120424f84bb0e5a1adc01d800d03961cac3ba800300660bfc03382dd20623834030c161035900ce01d8061006602a2033c6b70076002400682dd200e05843aa8e0d10ee00cc58f403b80061ee405d808a8057120403384a109761cac39687750d6e033417785d5218e177c2ba830f173e00ac00481a903260c0c006864305ca072c35084d70d9207c401d81ec819b120403384a109761cb435b872b0eea2e7c06680d705be002417f9023001200340e58481094212ec39582ff20621dd45cf81610fe621dc4c840d780a60182066c0870902019c25084bb0e5a1adc395800902c24164803875504b221dc4d94087801212d477340678902127c04384bb0e661a6c06680670e26035c0018033158d035e00180870902127c25d872d0d6e019c1c380d71a360022066c481093e12ec39686b7000603340b080d783ba26ea066c481093e12ec39686b70006095c0ee8b208173000c4cf90e71ca2209205ac003169e02ec59b40af801242fc71c908080b7127c00182c900b62b52054c87715c9029609982828147000c25a82b4812b000c24f847f002a2cb2041c003000a020c497408b8006001431b849f08fe2c8400a87a0810f000c0198946801308840044083800600148578aed090205242884067893e000c0028af5215e044421d81aa801300140044047808e227c4c6406388fe00544db4049893e238412a80bb0fb61cb446b8b9f05c20c7446c404792fa02ec4d0401b87c60402004c009003625d4023804900c6273c23f84950742000c4e882f909421f44006807d097a2d54033872d0bda261444f899680fb0f6c1f1807984f626ba033c2d908fe0be425084bd0e862d5439685790aee179c35b8ded1012052c39a83f900fa16ac03340638092002400189d1003625d402382f9090222fc00189d1205a1f2c4e640498012000c4e884a1137a01244e7800d04aa06043ed872d05c20c7405240498012011c00189d112ea0be4006800f937a11ec00189d11c021f2c2cf89cd0e3e003a023c0090006274400d89b500c60124004800313a2006c01f897505f226d423e8b550bda265c023887713090126004800313a2006c4da804900c70ec44e74049801202d44de800313a225d417c89b508fa1f2c4e6801b007e2d542f68997104a1cb435b84a100c63a0c4c281070ead006e471800980120004170804905ee006c418820b0d8637a436386b71bda1cac3be825510a201e47138f17010e022c37f8083135a055411988108107020c5a5408b841620c4363877d1bd2) (ReplayFast.packedGroup 6 0x2bdc000801702ce017c0af8a9b138a225c5648c110685005e000816700be2d040008167153600040b3800320562cc2001c00102ce017c5a0800102ce057c8338003003e017c4e28a9b164619fc5a184a71c4e22548138ac9161e195400c857509da28ac10d8034800700040b3805f168200045a1800102be419c24582cd0752008401d8a810d760c4435382450dca167c00b8e970006258a01dc00102be419c166821f138a05dc53640398002271201ac4a50c5a123406a83a91bd21dd47f586cb17423c442f584310dfa01c4063401f844a007a010c0011535007e000801f02ce2cfa00fc001003e00840b38b40804300ac010816702be000414a8dff0ee61a6c85689631396223c7988caa8067420c012402b8002059c54d402585da123416690ad0a6e03bc37140218002007c0b3802105162cfa010c00105de20ac54e8a9f0bc2129478b84690ef21df435b86c704120b6424682ef117623c200fc00102ce017a00dc00101b500562558476800700044fd80031461004e0008af680230004076400f80022522006c00114e643cc53740098002146a002c00114d9000e14480d08003000c000800903960014184900105c20c145f481330eb61c9c7dd40058006001400080090026081a001c005000600840078009001a00540b08fcb1309000e25a8003004218dc33f847f003e003c24f801505b200d41d88a97151a1834550801100362a52010c00f1546007c01980150012003416e81cb05fe1014007905702c200842b48e0300f60094221885e804b1204007800916ea03fc39689870d6e00943e54021801e00cc0068009002a058400f84810072072c17f88b5011200840154039801e244c82b89110f960bec0324033801e005401a8aa3093e0034240801f001e028c45a84bd0e561dd40198b9f150500d6007890e8067003400480331a36003c4c2403385ca002418187750396003c5d090f3070e40542ef8041151d007e007819b003d00ae3958775173e1cb435b88d7131225fc4bd872520b20a6c78b8986803f003c00a8481094212ec3958775173e2a0c00680091a3626140048303039603fa00ac00f00062a92007c005001d004624a84810075003e007802b0012003424f843b0882120400a803300220b740b0801f1f9638343bc872d173e12f41ed8079008d007e4e7800905fe120471381b51bce1ad456981930a2201ec03b40118056003c00f8015006600d401c8481088210ec24f8009007e0bbc0088387030a12f4023804f00fa346c55b40479582346c4de403f888222cc0278adc807300245808011070e273c68d8ad2806b110421d800d001200d40b080391f962374027804880731204220843b128a24d447381b500b2224a01ac0351282013c4984035801a00244a28935018a222444985670ac2026c049803880670054240849f001a003c0048033006a011c16e8fcb1c1a0584396803f0979011e0158015006a08ac43b8481093e0024001874d097a1cac3ba81b50116218a01ac00f002a00cc0068009006a3f2c0b088e2806b003c00a8033093e002425a80351dce016a019c94f10ee2c9a00ac033002a00ac2208003008e2c5c027c4950902127c01d4047816200aa01dc333031a09ea019c00f00062d3a00ac2d10902127c00780030066023400a8b288067000c597895702921eaa00fc01f001e00ac004800d05ba127c2218441090200cc01d8047009e383439684bd07b609ec064404f9632047c35a81b502c2274a023c009001a0b740198443093e011c7e5804f02c2018a027c16100d1011e0ab887712a500ee015843b08860034004800f16723f2c0b080b68067110c2408441093e0034004800316762c6c0198b5104f638341ed90d8803f00ac221849f0902003c01d83a100a62bfc5a580c9025e0bbc1ed801e807712040448aff00660bbc0c28b4a8067000c4aa809516a1003e002800f05be002417f9023006600ac221800f001200340018053090200ec2b48e1502c201ec28886b50eea06d40e8403b801e00ac221800d0012014c0e582ff02c200ea019c02b0886003c004800d03960bfc82c816100a600cc01dc82f0042239443b89b6801f0014007803b0056011c0068443087600440278ac1205a016c43b8abc80b7004448e404f80222b42023c047005600ec0078009001a22cc24b85c3205a013c093810300c1013e02d8877009e02e202dc9171c4e236a007c005001d016635a80ce801f12040048303007600ac00682e50396110402c805b001e125c8168e5d0b8617042af84751d7e09dc3648d43032602bc05289ae801f0bbc004800d005610ec0338941070e346c0074067805610ec4a088771639016e006844105ca22cc24b8e5d0b8617042af84751d7e09dc56e40598056110c006803b008e0654051849705de00240e582e509020c0c00184b50d0220bc3258e210e8616ec42386c8808f00ac221800d0122028c04b403b800a00ac0238443087600ec015843b0886011c004800d00a60164093810300b6125c2e180619f02107a02dc003166d014e0018b4c8077127c01d800d00b640b4029808280b7000c02d8af4808f011c0048d1b00b3000c4e840478056128c006843b008e014e1c3808c808f000c04180a315e900ee0018b07070e2552015c005005600ec0238009000600340e58b750e561dd4033805305fe))) (q (q (ReplayFast.packedGroup 6 0x168c13240259a36057c003800502c2088c009400f8022001c0b280130466003c01c82ed005a00a4012805909523fac3658ba10caa048c2ef8ed304060012007c011001d00a60088007014a1de43ba8028805b0044003802d01490096008800702ca004c052823302be00e417680250846048c5f0802d8d8637a4014c73d01aa0b8403940258022001c052815f0072129c0b28013047e0194024840505320092013c027005a00a40198ce2802b12441cb8014801f058c0af800e806700b41ad8cec805b009c014837106b23392014c37506e61652013c5211ef60ddc1b08db48033205c6c1400b885610b469b400182ce0002001c07100b6059c003800300562b9c005804f00322af2005cae7164a002c594829900a601c4001802b02c60c1c4da802705da129c0198b2680170b3425285e10532002a001c23f000600a40384003805601c40b3802d164a0a4c001402d80e2058c4da82ed000e0a2c447822316522c9c2258a608033088c1148a610586286a001c01900062af200cc05b009d000e02d8ae7009600ac0388003164e058c4da8167000e19c424984f3165200b458e8fdd0d6a37a47f582290246006450d402d80e219c43778056800701c40b48071000613cc0278abc80072b9c594804b00560bbc16983110dca37b45dc8b1d0dc637a4315888b00e2123401f86bb0d4e05b40168109048a000c3478163094a001c03781db0a8e26d473780aa8097016c0258ae680b705a4038404b80e233ec593804b000e08a41118a1b14c20b840b182711369013e573828d05d20b3402786f480af08a450d404f9bd201c45f3804e80a72af45738b2500e2058c0b889b4809f058c4da404b82ce01c2024c16700920bb402f8069011a0a64841404982ce028a005c2ef1a8d001e00388e302c6003a003c00f02d2001c494800b12a20124145894c8093003c029894f0ce2002c4a88929000e01242b1891c8093014c4a7892900922504377822511e901260078053129e124c0058951000e3f7435a8de91fd6048c6ac80198ec2170427385f900ba012a005c00f12520bb4003800b129a223c14a8273087e253c48e89410cce0f3447a84ff03062ebc49c400b801e12b400384f30cd624740cb906d0bbe250432f8019054e240c28f800b0c56253a003c049000e2544027894d053217840ef4007801e05a44948007001e00ac02b804f129a0b8c2e88887128215b448e40578092003c0158057000f001c4a740578926200a027c02b001e33ec027894e80a7001c494404f800e01264948169001d001e02782ed061e001c007902b111e25044a6804912a212b47a488971239013e24682d90056013c35b8ded10e618f403d81e10aa223d4768821f1205013e01582ed001e1b0c37290ad094e054402789510d1a13cc14c894c809f1b0c17686e5094e05440918779061e013c0ad865300da240c2ef8ed31239001e007800712a219ac337894d1252014c372823a80a7003c00389510cd62534246866f12521c8c01582d90d6e37b4439863d03c23b2447a40078c6e003c0038677009f01244a0902b005624a46ac82e1009e1c6413886e310f6240a027c2fb09523b243bc86c302b6194c7f5890304d60b0c48e404992521234713891d009200ac02786b50dc61da485c8a8b2159013e43d900712050126713891d046605547bf820d176d001e328894f091a0b6433d894d000e25043ee82311c4e167c02488ab1239001e16c902b1dfa00ac3b48ded0eea001c793891c806b00d4009808d0ce6019201ac03515fe19c458040358cee19d45a5402982d22b9a006c03d1ac90026014806b057e0ab402285510d4500060b280091e620002004c09905c208fc0af816500be023c0048079010200d40308077091a0b64254800d01123bc42f187790efa23c435b8ded0d8e3bec0ec400d85f6013a004c08f02be017c166800900c6014c04586c5010e229437187751de63e8c049400982be0264047809b05c2002403e805b001a020c027c2330e7a1de478b4009811e015c004821f009d003605f8ec90dc90026047809900ae0b840068233012a00240ef400d8e7a1de43618f110d96080c006405781320b840608271012a03c402b408f80be0234054815f0136016401c821f01320b840b2808f012e041c05880cb091a08fc069809f0aa200140608e030e8203d41e9409f895218ac16690530eda1da4089802d1bd2027c06c408f811e02660b28016811f023c04c80b3018202d60b2800081670fb407c813b0f3a1cec84740b1846e3a7204bc0a500be2c441d986b70aa2025c37287bd215a0004149802b00ae02be14680668153059400940a580be0232051c15f007100ae015890f009208ac546400180020d0a02fc00100bd0286000824881370004833409780023f8204ac0011c450136000804c812700045384091800222b2046c0011681022e0008b4481130004556408780022b32041c0011329020600089a280fb00044e340798002217203bc00115f101ce0008a2a80e30004591406980022cc2033c001159101960008b3e80c700044e4406180022bf202dc001139501660008b4280a700045a4404f800229ca024c00102d22a6a023c11d0ba2107a020c07301ce408201fc2ef09e100ee2818eb2806b00040b38afa8043124c33884cc803f18cc31a824c80330c2c76f40178002) (ReplayFast.packedGroup 6 0x460088042805b02f400b40278022387a011ce3b002d00867168016803f02b400b4005810a005a000c0170456006c00b8aff134a0084001848b00022c0c05180b3155e295c2538be700721b0c50586b7053e0012000c017134a194417d84a9003e00a402980930056023c0ee883f000100864d2803315fe025404d80af006a02d4581401f802e2c0458189a50b4a007600b80bd1c76218458189a50aa6155435a86bf09520bec3ba87730caa194c26d8734803300440188064802b01c41e9400b80521f02002c0050e49001e09d8000800b0b3400540018002001c01b40018022005400c813d000a026c0004019802a3b2c02a8019034a00245da401980121bca00ac007002a33c46e9806d1b790056003807b00b601ac6e040078032001c00a858d1bb1001e00c842d000d00662c68060800f001c6988095000e34c40388d35003234e40348d2e8033001c698801907022ed46958d3500be34ba00cc0071a6201c465a8d3500d634ba003c0071a56026c00c8021000e34ac00e83db0706009c04d80a501760234742801e80430f6c0138d2f1a7203ac0268d0a803f33dc0448d3c803b007469c803f1a69007604d8007003234aa003c09b000e0f6c00e808f000600a466383ab007634f200ec04b1a69001e04d8d390022007400f8cf7000e03740208d0a803f038c02c401d802232d4072800680330f6c0168091176a141c04c8cb5007a33dc0708016802b10cc2158d3480170b645804009804202ac054809500660024758851900fe002c0138eb90d9e148c0578337003e00542a5400b80220254019802100123ac403f8519015602a4033839700a234ec09d801d013a002c0df8018803b09a45ef4009812a004c00880ab0152007402e807d00ae418400485230361007604a8013002202ac054803d1f5e00740138ea300a20cd430385870362005200ec011015202547d7803d0066004c055802d0a0e148c3b5853b003e06bc057802f002a195c00e8402804302ac054809b012a00cc0a08145028601142a88eb100c600f4011860100a2006c013804900421062033c0a90e7202aa02ec38500b901860458dbc806f00dc6de80791b3d00de030803680cb3a1403a400d80ba00340134037806e36aa010c033015e00b405480ab0042029c2ba8067094a3c144d28065139d019e4e88b4f16060bb45fc8de9014101961e480a080c700cc04a8eb6804b00946d5806319e10026018803301523adc02886070a06002400a405d81060194041806719ba017467140678106019c0398d9a80f301e46e0406180c2017c6e9403780d236b2000c037000102ee298800080eb01d40004015802a0002024c049000102e62358000800b001400040b79cee0002010c021000102d63ca8000816710dc00040b190860002057c3f3000102ae3eb800081531cdc00040a58ad60002051c4f3000102863f68000813f1324000409b96c6000204cce890001025e33a8000812b0fac00040938ce20002048c4cd0001023e4068000811b14341a5407187de0002032c07100ca012c66c408b9a5e10bc6e34089875e000a012c08900d600946cf408999ce017c66f406380c636f2043c4cb0001020e0418da119b601ac6cc40838106338402f8ce8810700940318db280ef000c03b80168087010c00340398dae3d5200ac601002a00e43eb40818456269203fce3d000101f60188ea280f733c4679806919cd01d625585d900ea39da021c22b044e282a00cc789003236042198d8a803310b400c4037806e0d142478042804b0db4012407986d6009203bc3df004901ce1b4802480e30dcc012406f888a0092036c363004901ae1b0802480d30d7c012406786ba0092032c3590049018e1ab802480c30d54012405f86a6009202ec3510049016e1bb8024807f0dc4012400b801600fa02cc36709f5011e24b804680af039c3db405399f60002027c4a50ef5012e1b2802480931ddc335853c8017002c69984331ba100fe6968dbb085e36fa01cc4010e8100ce2488000805f0054000402d89560002014c4930001009e1c58027004b003c56e801b82d2000200bc011000d003e00780008027058c000401182ce0002007c1670456001a002c45d1a9d000600080050456004a002c00702be00140008039001e00ac0528013016a089403982e104e100160008013000a02ba007c0010026001403380a500fe005a000c00f0002101c046848d05b218ac0028067003619b40328011005608bc6ff85a70ede1dc43b986d30d323d1c0bd816100720bcc7aa88730dbe01cc03d81c51a390006002806700b200040038b9f0efe1a6c012800500ce004c00887130055009602c8161000a019c7138038800305940008059094a001403385ed00263ce4052877501aa01ca00bc00100e5003e0b28006800b0014012816b000a003c00b400582ca001c01280390052019400280ad005a30fc02c402d800e001401480650036009401c800f005619a481f808c800b00a4032801b001e00ac002802d00b219a40468dff0b4e1dc4712869900e60774439800300f600ba016c0050052009401c800f0056194480380a10d6a0774001822700e6072c81b402980360c3c0128039001e00ac048860b0cda00d402c848d005200148038fcb0d6a3d540394029a0be02b410e85a50d863c146f685770af21a2439a84fd1d4e)) (q (ReplayFast.packedGroup 3 0x4580800303ee00740168dff0aa200ac0e58026800b00540068003000a021c00c8007010e002c00f83bb0049007e0438d08803301bc000400d80060014000807700de341400c800c802b00a40078071013e023c04b800316060004014808f012e01c404f803115de129c002848b0c5a0bec13085e11c4e30fc87986b5014e007c3bc877d0a22051c363810717c2048c01780150b0e14ac2948283148500be01782e500660fe41fe8ebb0db63c0c36483c701620e8c1d384151b4900ce0178097008e02e451f8279069100c60008b0305f630fc02780a7071e02da013c0271c2100be30580018026000200bc081002d) (ReplayFast.packedGroup 1 0x9801b002e000400d80108003002400d8005001e05340018b0100461ad435f8de90ee600040108a568003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27813 : (runProg 6 (evenMask 217) (s27813,get4 s27813 0) p27813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h24 h43 h56 h64 h76 h80 h92 h99 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u107 := (R u43 Z2189 43)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s27813 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4367,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1157 24),Z5452,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u109 Z2128 109),Z6386,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3047⟩,⟨⟨(R u14 Z256 14),Z4587,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1409 u92 92),Z5593,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6602 u108 108),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u65 Z447 65),Z4819,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1583 93),(R (R Z5748 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2530 49),(R Z6994 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3668⟩,⟨⟨Z908,Z5240,Z908,Z908⟩,⟨Z1863,Z6018,Z1863,Z1863⟩,⟨(R u103 Z2829 103),(R (R (R Z7698 u92 92) u99 99) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4419,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R u20 Z1207 20) 24),Z5480,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨(R Z2186 u108 108),Z6430,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3099 u108 108)⟩,⟨⟨(R Z297 u78 78),(R (R Z4660 u56 56) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1473 29),(R (R Z5647 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2385 45),(R (R Z6652 u64 64) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3352⟩,⟨⟨(R Z510 u78 78),Z4847,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5801,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),Z7318,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3735⟩,⟨⟨(R u20 Z991 20),Z5261,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1924,Z6070,Z1924,Z1924⟩,⟨Z2952,(R Z7741 u108 108),Z2952,Z2952⟩,Z4015⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4487,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1310,(R (R Z5517 u56 56) u120 120),Z1310,Z1310⟩,⟨(R u43 Z2247 43),(R Z6520 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3195⟩,⟨⟨(R u103 Z336 103),(R (R Z4715 u56 56) u120 120),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1497 93),(R (R Z5689 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6807 u92 92),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3460⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4885 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1758,(R (R Z5864 u56 56) u120 120),Z1758,Z1758⟩,⟨Z2681,(R Z7494 u108 108),Z2681,Z2681⟩,Z3810⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z5296,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1973,(R Z6190 u92 92),Z1973,Z1973⟩,⟨Z2983,(R (R Z7786 u64 64) u99 99),Z2983,Z2983⟩,Z4200⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4537 u56 56) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1357 u92 92),(R (R Z5555 u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2316 109),(R Z6566 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3261⟩,⟨⟨Z366,Z4777,Z366,Z366⟩,⟨(R u93 Z1531 93),Z5715,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R Z6848 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3613⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5215,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1827,Z5980,Z1827,Z1827⟩,⟨Z2770,(R (R Z7538 u64 64) u99 99),Z2770,Z2770⟩,Z3854⟩,⟨⟨(R u24 Z1111 24),Z5429,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2045,Z6274,Z2045,Z2045⟩,(R u43 Z3005 43),Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4376,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1191,Z5459,Z1191,Z1191⟩,⟨Z2150,(R Z6406 u92 92),Z2150,Z2150⟩,(R Z3051 u107 107)⟩,⟨⟨(R u14 Z265 14),Z4604,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u20 Z1415 20),Z5601,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2337 45),Z6610,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3319⟩,⟨⟨(R u14 Z465 14),Z4825,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1593 93),Z5752,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),(R (R Z7021 u64 64) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3691⟩,⟨⟨(R Z932 u84 84),Z5245,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z6028 u64 64),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u103 Z2833 103),(R (R Z7712 u92 92) u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3996⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4443,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1215 24),Z5493,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u43 Z2193 43),(R Z6496 u92 92),(R u43 Z2193 43),(R u43 Z2193 43)⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨Z302,Z4671,Z302,Z302⟩,⟨(R u93 Z1485 93),Z5654,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),Z6668,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3385⟩,⟨⟨(R u43 Z531 43),(R (R Z4855 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1723,(R (R Z5813 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2612 113),Z7354,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3756⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z5266,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1934,Z6082,Z1934,Z1934⟩,⟨Z2962,(R Z7748 u108 108),Z2962,Z2962⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4503,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1322,(R (R Z5528 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2254,(R (R Z6532 u64 64) u92 92),Z2254,Z2254⟩,Z3206⟩,⟨⟨Z343,(R (R Z4719 u56 56) u120 120),Z343,Z343⟩,⟨(R u29 Z1501 29),(R (R Z5698 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2477 80),Z6813,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3467⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4894 u56 56) u120 120),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1762,Z5868,Z1762,Z1762⟩,⟨(R u49 Z2693 49),(R Z7514 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3817⟩,⟨⟨Z1065,Z5305,Z1065,Z1065⟩,⟨(R u103 Z2011 103),(R Z6206 u108 108),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2987,(R Z7797 u108 108),Z2987,Z2987⟩,Z4219⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4543,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1369,Z5570,Z1369,Z1369⟩,⟨(R u109 Z2320 109),(R (R Z6574 u99 99) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3294⟩,⟨⟨(R u80 Z381 80),Z4783,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1554 29),Z5722,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),(R Z6856 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3619⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5220,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1831,Z5992,Z1831,Z1831⟩,⟨Z2780,(R Z7556 u64 64),Z2780,Z2780⟩,Z3873⟩,⟨⟨Z1140,Z5434,Z1140,Z1140⟩,⟨(R u103 Z2057 103),(R Z6358 u92 92),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3012,Z4325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4388,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1197 u88 88),Z5463,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2157,(R Z6414 u99 99),Z2157,Z2157⟩,Z3060⟩,⟨⟨Z277,Z4611,Z277,Z277⟩,⟨(R u20 Z1422 20),Z5607,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u109 Z2357 109),(R Z6634 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3325⟩,⟨⟨(R u14 Z478 14),Z4835,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5782,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R Z7130 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3716⟩,⟨⟨Z979,Z5249,Z979,Z979⟩,⟨(R u45 Z1879 45),Z6046,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2921 113),(R Z7725 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4001⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4456 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1278,Z5502,Z1278,Z1278⟩,⟨(R u43 Z2205 43),(R Z6504 u92 92),(R u43 Z2205 43),(R u43 Z2205 43)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z317,(R (R Z4695 u56 56) u120 120),Z317,Z317⟩,⟨(R u93 Z1489 93),Z5660,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6696,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3417⟩,⟨⟨(R u76 Z543 76),(R (R Z4864 u56 56) u120 120),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1737,(R (R Z5843 u56 56) u120 120),Z1737,Z1737⟩,⟨(R Z2649 u56 56),(R Z7376 u64 64),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3763⟩,⟨⟨(R u20 Z999 20),Z5274,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1943,Z6106,Z1943,Z1943⟩,⟨Z2968,(R Z7767 u64 64),Z2968,Z2968⟩,Z4039⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4512,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1329,Z5532,Z1329,Z1329⟩,⟨(R u45 Z2297 45),Z6540,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3211⟩,⟨⟨Z347,Z4731,Z347,Z347⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5702 u56 56) u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2497 49),(R (R Z6832 u92 92) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3564⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4900 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1819,Z5872,Z1819,Z1819⟩,⟨Z2734,(R Z7519 u92 92),Z2734,Z2734⟩,Z3824⟩,⟨⟨(R u93 Z1082 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 (R Z2025 u99 99) 103),Z6240,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2991,(R Z7821 u108 108),Z2991,Z2991⟩,(R (R Z4237 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4551,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1382,Z5579,Z1382,Z1382⟩,⟨(R u109 Z2324 109),(R Z6580 u99 99),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3302⟩,⟨⟨(R u80 Z390 80),Z4804,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1564 29),Z5735,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5228,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1835,(R Z6002 u108 108),Z1835,Z1835⟩,⟨(R Z2784 u120 120),(R Z7590 u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3878⟩,⟨⟨(R Z1145 u88 88),Z5441,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2063 103),(R Z6366 u99 99),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3026,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4407 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5474,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2182,(R Z6422 u108 108),Z2182,Z2182⟩,Z3079⟩,⟨⟨Z289,Z4620,Z289,Z289⟩,⟨(R u20 Z1431 20),(R (R Z5634 u56 56) u120 120),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u109 Z2363 109),(R Z6646 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3337⟩,⟨⟨(R u76 Z499 76),Z4840,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5786,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),(R Z7204 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3724⟩,⟨⟨(R Z985 u84 84),Z5255,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u109 Z1905 109),(R Z6058 u92 92),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2934 113),(R Z7733 u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4005⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4468,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1292 93),Z5506,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2212 43),(R Z6512 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3175⟩,⟨⟨Z332,Z4708,Z332,Z332⟩,⟨(R u93 Z1493 93),Z5669,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2457 u16 16),Z6798,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3454⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4872 u56 56) u120 120),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1753,Z5850,Z1753,Z1753⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z7387 u64 64),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,Z3771⟩,⟨⟨(R u20 Z1003 20),Z5283,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1966,Z6146,Z1966,Z1966⟩,⟨Z2976,(R (R Z7775 u64 64) u99 99),Z2976,Z2976⟩,Z4047⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4525,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1353,Z5540,Z1353,Z1353⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6548,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3242⟩,⟨⟨Z357,Z4772,Z357,Z357⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5707,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2504 49),(R Z6839 u99 99),(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3589⟩,⟨⟨(R u80 Z757 80),Z5209,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1823,Z5966,Z1823,Z1823⟩,⟨Z2754,(R Z7530 u64 64),Z2754,Z2754⟩,Z3843⟩,⟨⟨(R u24 Z1099 24),Z5420,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z6252 u92 92),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2995,(R (R Z7832 u64 64) u108 108),Z2995,Z2995⟩,Z4243⟩⟩,⟨⟨⟨Z244,(R (R Z4575 u56 56) u120 120),Z244,Z244⟩,⟨Z1404,(R (R Z5583 u56 56) u120 120),Z1404,Z1404⟩,⟨Z2329,(R Z6596 u99 99),Z2329,Z2329⟩,(R Z3311 u120 120)⟩,⟨⟨(R Z402 u88 88),Z4811,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 Z1568 29),Z5744,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2523 49),Z6946,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3651⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5234,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1840,Z6010,Z1840,Z1840⟩,⟨Z2805,(R (R Z7688 u92 92) u99 99),Z2805,Z2805⟩,Z3882⟩,⟨⟨(R u24 Z1149 24),Z5447,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2083,Z6378,Z2083,Z2083⟩,Z3034,Z4357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4368,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1158 24),Z5453,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2133 u107 107),Z6391,(R Z2133 u107 107),(R Z2133 u107 107)⟩,(R Z3048 u107 107)⟩,⟨⟨(R u14 Z261 14),Z4588,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1410 u92 92),(R (R Z5594 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2334 45),(R Z6604 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u65 Z452 65),(R (R Z4822 u56 56) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1590 93),(R (R Z5749 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),(R Z7000 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3675⟩,⟨⟨Z926,Z5242,Z926,Z926⟩,⟨(R (R Z1865 u99 99) u108 108),Z6022,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u103 Z2830 103),(R (R Z7703 u92 92) u99 99),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3989⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4427,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1209 24),(R (R Z5490 u56 56) u120 120),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2187,Z6432,Z2187,Z2187⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R Z298 u78 78),Z4663,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1476 29),(R (R Z5648 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2386 45),Z6654,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3359⟩,⟨⟨Z512,Z4848,Z512,Z512⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5807 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7344 u92 92) u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3738⟩,⟨⟨(R u20 Z992 20),Z5263,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1927,(R Z6074 u108 108),Z1927,Z1927⟩,⟨Z2953,Z7745,Z2953,Z2953⟩,Z4016⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4498 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1311,Z5521,Z1311,Z1311⟩,⟨(R u43 Z2248 43),(R Z6524 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3199⟩,⟨⟨Z340,(R (R Z4716 u56 56) u120 120),Z340,Z340⟩,⟨(R u93 Z1498 93),Z5690,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2470 80),Z6810,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3462⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4886,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1759,(R (R Z5865 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u49 Z2682 49),Z7496,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3811⟩,⟨⟨(R u20 Z1009 20),Z5297,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1974,(R Z6192 u92 92),Z1974,Z1974⟩,⟨Z2984,(R Z7789 u99 99),Z2984,Z2984⟩,Z4203⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4538 u56 56) u120 120),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1358,Z5556,Z1358,Z1358⟩,⟨(R u109 Z2317 109),(R Z6568 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3263⟩,⟨⟨(R u24 Z369 24),(R (R Z4780 u56 56) u120 120),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1533 93),Z5716,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),(R (R Z6849 u99 99) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3614⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5217,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1828,(R Z5986 u92 92),Z1828,Z1828⟩,⟨Z2777,(R Z7539 u108 108),Z2777,Z2777⟩,Z3861⟩,⟨⟨Z1114,Z5430,Z1114,Z1114⟩,⟨Z2048,Z6286,Z2048,Z2048⟩,Z3006,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4381,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1193,(R (R Z5460 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2151,(R Z6408 u92 92),Z2151,Z2151⟩,Z3052⟩,⟨⟨(R u14 Z267 14),(R (R Z4605 u56 56) u120 120),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1417,Z5603,Z1417,Z1417⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6624,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3320⟩,⟨⟨(R u14 Z466 14),Z4827,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1594 93),(R (R Z5757 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),(R Z7067 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3708⟩,⟨⟨(R Z933 u84 84),Z5246,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1869 u99 99) u108 108),Z6030,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R Z2835 u120 120),(R (R Z7716 u92 92) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4449,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u20 Z1218 20) 24),(R (R Z5499 u56 56) u120 120),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨(R u43 Z2197 43),(R (R Z6498 u92 92) u99 99),(R u43 Z2197 43),(R u43 Z2197 43)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z305,Z4672,Z305,Z305⟩,⟨(R u93 Z1486 93),Z5656,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6670 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3390⟩,⟨⟨(R Z533 u12 12),Z4856,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1734,Z5814,Z1734,Z1734⟩,⟨(R u113 Z2614 113),(R Z7361 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3758⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z5267,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1936,Z6084,Z1936,Z1936⟩,⟨Z2964,(R (R Z7753 u64 64) u108 108),Z2964,Z2964⟩,(R (R Z4034 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4507,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1323,Z5529,Z1323,Z1323⟩,⟨Z2256,(R Z6534 u99 99),Z2256,Z2256⟩,Z3207⟩,⟨⟨(R u103 Z344 103),(R (R Z4720 u56 56) u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1502 29),Z5699,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2481 80),(R Z6817 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3496⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4895,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1763,(R (R Z5869 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u113 Z2708 113),(R (R Z7515 u92 92) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3818⟩,⟨⟨(R u93 Z1070 93),Z5306,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2013 103),Z6210,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2988,(R Z7798 u108 108),Z2988,Z2988⟩,Z4220⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4545,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1370,Z5571,Z1370,Z1370⟩,⟨(R u109 Z2321 109),(R (R Z6575 u99 99) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3296⟩,⟨⟨(R u80 Z384 80),Z4801,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1555 29),Z5723,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),Z6857,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3620⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z5221,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1832,(R Z5994 u99 99),Z1832,Z1832⟩,⟨(R Z2781 u120 120),(R Z7582 u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3874⟩,⟨⟨(R Z1142 u88 88),Z5436,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2058 103),(R Z6360 u92 92),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u43 Z3016 43),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4401,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1198 u88 88),Z5464,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2159,(R Z6416 u99 99),Z2159,Z2159⟩,Z3062⟩,⟨⟨Z283,Z4612,Z283,Z283⟩,⟨(R u20 Z1424 20),Z5608,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2358 109),(R Z6636 u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3328⟩,⟨⟨(R Z483 u12 12),Z4836,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u80 Z1642 80),(R (R Z5783 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2557 113),(R Z7136 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3718⟩,⟨⟨Z980,Z5251,Z980,Z980⟩,⟨(R u45 Z1880 45),Z6048,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2927 113),(R (R Z7726 u64 64) u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4459,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1281 93),(R (R Z5503 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u43 Z2209 43),(R (R Z6506 u92 92) u108 108),(R u43 Z2209 43),(R u43 Z2209 43)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z323 u39 39),(R (R Z4696 u56 56) u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1490 93),Z5661,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2424 109),(R Z6772 u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3422⟩,⟨⟨(R u76 Z544 76),Z4865,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1749,(R (R Z5847 u56 56) u120 120),Z1749,Z1749⟩,⟨Z2662,(R Z7377 u108 108),Z2662,Z2662⟩,Z3764⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z5278,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1946,(R Z6126 u92 92),Z1946,Z1946⟩,⟨Z2970,(R (R Z7769 u99 99) u108 108),Z2970,Z2970⟩,Z4041⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4516,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1341,Z5535,Z1341,Z1341⟩,⟨(R u45 Z2298 45),(R Z6542 u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z353,Z4732,Z353,Z353⟩,⟨(R u29 Z1507 29),(R (R Z5703 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2499 49),(R Z6833 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3566⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4901,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1820,Z5954,Z1820,Z1820⟩,⟨Z2742,(R (R Z7521 u64 64) u92 92),Z2742,Z2742⟩,Z3825⟩,⟨⟨(R u93 Z1083 93),Z5310,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z6242,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2992,(R (R Z7822 u64 64) u108 108),Z2992,Z2992⟩,(R (R Z4238 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4553,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1383,Z5580,Z1383,Z1383⟩,⟨(R u109 Z2325 109),(R Z6582 u99 99),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3303⟩,⟨⟨Z392,Z4806,Z392,Z392⟩,⟨(R u29 Z1565 29),Z5736,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),(R Z6873 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5230,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1836,(R Z6004 u108 108),Z1836,Z1836⟩,⟨(R Z2786 u120 120),(R (R Z7617 u64 64) u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3879⟩,⟨⟨Z1146,Z5442,Z1146,Z1146⟩,⟨Z2067,(R Z6368 u99 99),Z2067,Z2067⟩,Z3029,(R (R Z4354 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4408 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1203 24),(R (R Z5477 u56 56) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2183 u108 108),(R Z6424 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3080⟩,⟨⟨Z292,Z4656,Z292,Z292⟩,⟨(R u29 Z1468 29),(R (R Z5643 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2381 u78 78),(R Z6648 u108 108),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3339⟩,⟨⟨(R u76 Z500 76),Z4842,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5787,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),(R Z7311 u99 99),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3726⟩,⟨⟨(R Z986 u84 84),Z5256,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u109 Z1906 109),Z6062,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2939 113),(R (R Z7734 u99 99) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4011⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4469,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1293 93),Z5507,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2243 43),(R Z6514 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u103 Z333 103),(R (R Z4711 u56 56) u120 120),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1494 93),Z5673,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6799 u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3455⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4873,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1754,Z5851,Z1754,Z1754⟩,⟨(R (R Z2677 u84 84) u120 120),Z7390,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3773⟩,⟨⟨(R u20 Z1004 20),Z5284,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1969,Z6150,Z1969,Z1969⟩,⟨Z2978,(R (R Z7776 u99 99) u108 108),Z2978,Z2978⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4527,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1354 u92 92),Z5541,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2313 109),Z6550,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3258⟩,⟨⟨(R u24 Z359 24),Z4773,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1527 93),Z5710,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),Z6840,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3591⟩,⟨⟨(R u80 Z758 80),Z5211,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1824,Z5974,Z1824,Z1824⟩,⟨(R Z2757 u56 56),(R Z7531 u99 99),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3845⟩,⟨⟨Z1105,Z5422,Z1105,Z1105⟩,⟨Z2030,(R Z6266 u108 108),Z2030,Z2030⟩,⟨Z2997,(R Z7842 u64 64),Z2997,Z2997⟩,Z4247⟩⟩,⟨⟨⟨Z247,(R (R Z4576 u56 56) u120 120),Z247,Z247⟩,⟨Z1406,Z5585,Z1406,Z1406⟩,⟨(R u45 Z2330 45),(R (R Z6598 u64 64) u99 99),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u1 Z408 1),Z4812,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1569 29),Z5745,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2525 49),(R Z6948 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3656⟩,⟨⟨Z883,Z5235,Z883,Z883⟩,⟨Z1856,Z6012,Z1856,Z1856⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7689 u92 92),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z3883⟩,⟨⟨(R u24 Z1151 24),Z5449,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u45 (R u43 Z2084 43) 45),Z6380,(R u45 (R u43 Z2084 43) 45),(R u45 (R u43 Z2084 43) 45)⟩,Z3038,Z4360⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4371,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1164,Z5455,Z1164,Z1164⟩,⟨Z2136,Z6392,Z2136,Z2136⟩,(R Z3049 u107 107)⟩,⟨⟨(R u14 Z262 14),Z4595,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1411 u92 92),Z5598,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2335 45),Z6606,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3317⟩,⟨⟨Z455,Z4823,Z455,Z455⟩,⟨(R u93 Z1591 93),Z5750,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2550 113),(R Z7009 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3689⟩,⟨⟨Z927,(R (R Z5243 u56 56) u120 120),Z927,Z927⟩,⟨(R (R Z1866 u99 99) u108 108),Z6024,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2831,(R (R (R Z7704 u64 64) u92 92) u99 99),Z2831,Z2831⟩,Z3990⟩⟩,⟨⟨⟨Z35,Z4428,Z35,Z35⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5491,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R Z2188 u108 108),(R Z6448 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R Z299 u78 78),Z4664,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5649 u56 56) u120 120),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6656,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3372⟩,⟨⟨Z524,Z4850,Z524,Z524⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5811 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7346 u92 92) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3739⟩,⟨⟨(R u20 Z993 20),(R (R Z5264 u56 56) u120 120),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1928,Z6078,Z1928,Z1928⟩,⟨Z2958,Z7746,Z2958,Z2958⟩,Z4023⟩⟩,⟨⟨⟨Z88,(R (R Z4499 u56 56) u120 120),Z88,Z88⟩,⟨Z1317,Z5523,Z1317,Z1317⟩,⟨(R u43 Z2250 43),(R Z6526 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3201⟩,⟨⟨(R u103 Z341 103),(R (R Z4717 u56 56) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1499 93),Z5691,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2471 80),(R Z6811 u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3463⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4887,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1760,Z5866,Z1760,Z1760⟩,⟨(R u49 Z2687 49),(R Z7500 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3813⟩,⟨⟨Z1042,(R (R Z5303 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1975,Z6196,Z1975,Z1975⟩,⟨Z2985,(R (R Z7795 u64 64) u99 99),Z2985,Z2985⟩,Z4215⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4539 u56 56) u120 120),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1359 u92 92),Z5558,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2318 109),(R Z6570 u99 99),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3291⟩,⟨⟨(R u24 Z372 24),Z4781,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1535 93),Z5718,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),(R Z6850 u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3615⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z5218 u56 56) u120 120),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1829,(R Z5988 u92 92),Z1829,Z1829⟩,⟨Z2778,(R Z7550 u108 108),Z2778,Z2778⟩,Z3866⟩,⟨⟨Z1128,Z5432,Z1128,Z1128⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6292 u64 64),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R u43 Z3009 43),Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4384,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1195 u88 88),Z5461,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2152,Z6410,Z2152,Z2152⟩,Z3055⟩,⟨⟨Z270,(R (R Z4607 u56 56) u120 120),Z270,Z270⟩,⟨(R u20 Z1418 20),(R (R Z5604 u56 56) u120 120),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6630 u108 108),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3321⟩,⟨⟨(R u14 Z476 14),Z4829,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1595 93),(R (R Z5770 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2554 113),(R Z7106 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3710⟩,⟨⟨Z934,Z5247,Z934,Z934⟩,⟨(R Z1870 u108 108),Z6034,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2893,(R (R (R Z7717 u64 64) u92 92) u108 108),Z2893,Z2893⟩,Z3999⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4452,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1254,Z5500,Z1254,Z1254⟩,⟨(R u43 Z2198 43),(R (R Z6500 u92 92) u99 99),(R u43 Z2198 43),(R u43 Z2198 43)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z308,(R (R Z4693 u56 56) u120 120),Z308,Z308⟩,⟨(R u93 Z1487 93),Z5658,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2411 109),(R Z6672 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3412⟩,⟨⟨(R u76 Z539 76),Z4857,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1735,Z5815,Z1735,Z1735⟩,⟨(R u113 Z2616 113),(R Z7364 u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3759⟩,⟨⟨(R u20 Z997 20),Z5272,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1937,Z6090,Z1937,Z1937⟩,⟨Z2965,(R Z7758 u64 64),Z2965,Z2965⟩,(R (R Z4035 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4508,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1327,Z5530,Z1327,Z1327⟩,⟨Z2259,(R Z6536 u99 99),Z2259,Z2259⟩,Z3208⟩,⟨⟨(R u103 Z345 103),Z4723,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5700,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R Z2482 u108 108),(R Z6829 u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3524⟩,⟨⟨Z724,(R (R Z4898 u56 56) u120 120),Z724,Z724⟩,⟨(R Z1788 u39 39),(R (R Z5870 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2714 113),(R Z7516 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3821⟩,⟨⟨(R u93 Z1076 93),(R (R Z5307 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2023 103),Z6224,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2989,(R (R Z7802 u64 64) u108 108),Z2989,Z2989⟩,Z4227⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4547,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1376,(R (R Z5577 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u109 Z2322 109),(R (R Z6576 u99 99) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3297⟩,⟨⟨Z386,Z4802,Z386,Z386⟩,⟨(R u29 Z1556 29),Z5724,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2514 113),(R Z6863 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5223,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,(R Z5996 u99 99),Z1833,Z1833⟩,⟨(R Z2782 u120 120),(R Z7583 u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3875⟩,⟨⟨(R Z1143 u88 88),(R (R Z5439 u56 56) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2060 103),Z6362,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u43 Z3018 43),Z4333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4405 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1199 u88 88),(R (R Z5469 u56 56) u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2170,Z6418,Z2170,Z2170⟩,Z3068⟩,⟨⟨Z285,Z4615,Z285,Z285⟩,⟨Z1426,(R (R Z5613 u56 56) u120 120),Z1426,Z1426⟩,⟨(R u109 Z2360 109),(R Z6640 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3331⟩,⟨⟨(R u76 Z488 76),Z4837,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u80 Z1648 80),(R (R Z5784 u56 56) u120 120),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2558 113),Z7168,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3719⟩,⟨⟨Z981,Z5253,Z981,Z981⟩,⟨(R Z1894 u39 39),Z6050,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2928 113),(R (R Z7729 u64 64) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4003⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4463,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1286 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u43 Z2210 43),(R (R Z6508 u92 92) u108 108),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z329,Z4700,Z329,Z329⟩,⟨(R u93 Z1491 93),Z5662,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,(R Z6778 u64 64),Z2435,Z2435⟩,Z3451⟩,⟨⟨(R u76 Z546 76),Z4866,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1750,(R (R Z5848 u56 56) u120 120),Z1750,Z1750⟩,⟨Z2668,(R (R Z7382 u64 64) u108 108),Z2668,Z2668⟩,Z3765⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R (R Z5281 u56 56) u120 120),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1962,(R Z6134 u99 99),Z1962,Z1962⟩,⟨Z2973,(R Z7770 u99 99),Z2973,Z2973⟩,Z4043⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4519,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1342,Z5537,Z1342,Z1342⟩,⟨(R u45 Z2302 45),(R Z6544 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z354,Z4769,Z354,Z354⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5704 u56 56) u120 120),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2500 49),(R Z6834 u92 92),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3572⟩,⟨⟨(R Z750 u13 13),Z4902,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1821,Z5958,Z1821,Z1821⟩,⟨Z2751,(R Z7522 u99 99),Z2751,Z2751⟩,Z3830⟩,⟨⟨Z1095,Z5311,Z1095,Z1095⟩,⟨(R u103 Z2027 103),Z6244,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2993,(R Z7825 u108 108),Z2993,Z2993⟩,(R (R Z4239 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4556,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1401,(R (R Z5581 u56 56) u120 120),Z1401,Z1401⟩,⟨(R u109 Z2326 109),(R Z6584 u99 99),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3306⟩,⟨⟨(R u80 Z394 80),(R (R Z4809 u56 56) u120 120),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1566 29),Z5737,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),Z6876,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5231 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,Z6006,Z1837,Z1837⟩,⟨Z2787,(R Z7622 u64 64),Z2787,Z2787⟩,Z3880⟩,⟨⟨(R Z1147 u88 88),Z5443,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2069,(R Z6374 u108 108),Z2069,Z2069⟩,Z3030,(R (R Z4355 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4411,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1204 24),Z5478,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2184 u108 108),Z6426,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3083⟩,⟨⟨(R Z294 u78 78),(R (R Z4657 u56 56) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 Z1469 29),Z5644,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,(R (R Z6650 u64 64) u108 108),Z2382,Z2382⟩,Z3341⟩,⟨⟨(R u76 Z501 76),(R (R Z4845 u56 56) u120 120),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5798 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),Z7312,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3730⟩,⟨⟨Z988,Z5257,Z988,Z988⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6064,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2942,(R Z7735 u99 99),Z2942,Z2942⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4471,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1304,Z5508,Z1304,Z1304⟩,⟨(R u43 Z2244 43),(R Z6516 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3182 u64 64)⟩,⟨⟨Z334,(R (R Z4712 u56 56) u120 120),Z334,Z334⟩,⟨(R u93 Z1495 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6801,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3456⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4874,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1755,Z5852,Z1755,Z1755⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z7391 u64 64),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,Z3793⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R (R Z5294 u56 56) u120 120),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1971,(R Z6166 u64 64),Z1971,Z1971⟩,⟨Z2979,(R (R (R Z7781 u64 64) u99 99) u108 108),Z2979,Z2979⟩,Z4196⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4533,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z1355 u92 92),(R (R Z5547 u56 56) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2314 109),Z6552,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3259⟩,⟨⟨(R u24 Z363 24),Z4774,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1528 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R Z6841 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3595⟩,⟨⟨Z776,Z5212,Z776,Z776⟩,⟨Z1825,Z5976,Z1825,Z1825⟩,⟨Z2768,(R (R Z7532 u99 99) u108 108),Z2768,Z2768⟩,Z3847⟩,⟨⟨(R u24 Z1107 24),Z5426,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2041,(R Z6268 u108 108),Z2041,Z2041⟩,Z2998,Z4248⟩⟩,⟨⟨⟨(R u14 Z249 14),Z4583,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1407 u92 92),Z5586,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2331 45),(R (R Z6599 u64 64) u99 99),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3313⟩,⟨⟨(R u1 Z414 1),Z4814,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1580 93),Z5746,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2527 49),(R Z6958 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3661⟩,⟨⟨(R u20 Z894 20),Z5236,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1857,Z6014,Z1857,Z1857⟩,⟨(R u103 Z2827 103),(R (R Z7690 u92 92) u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3885⟩,⟨⟨(R u24 Z1154 24),(R (R Z5450 u56 56) u120 120),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2115 109),Z6382,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3043,Z4361⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4372,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1186,Z5457,Z1186,Z1186⟩,⟨Z2146,(R Z6400 u64 64),Z2146,Z2146⟩,(R Z3050 u107 107)⟩,⟨⟨(R u14 Z264 14),Z4596,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1414,Z5599,Z1414,Z1414⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6608,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3318⟩,⟨⟨Z459,Z4824,Z459,Z459⟩,⟨(R u93 Z1592 93),Z5751,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2551 113),(R Z7015 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3690⟩,⟨⟨(R Z931 u84 84),Z5244,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1867 u99 99),(R Z6026 u64 64),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u103 Z2832 103),(R (R Z7705 u92 92) u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3994⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4435,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 (R u20 Z1213 20) 24),Z5492,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨(R u43 Z2192 43),(R Z6494 u92 92),(R u43 Z2192 43),(R u43 Z2192 43)⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨Z300,Z4667,Z300,Z300⟩,⟨(R u93 Z1484 93),Z5652,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6658,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3375⟩,⟨⟨(R u43 Z525 43),Z4852,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1712,(R (R Z5812 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2605 113),(R Z7351 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3741⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z5265,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1930,Z6080,Z1930,Z1930⟩,⟨Z2959,(R Z7747 u64 64),Z2959,Z2959⟩,Z4024⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4500 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1321,Z5525,Z1321,Z1321⟩,⟨Z2253,(R Z6528 u92 92),Z2253,Z2253⟩,Z3205⟩,⟨⟨(R u103 Z342 103),(R (R Z4718 u56 56) u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1500,Z5692,Z1500,Z1500⟩,⟨(R u80 Z2476 80),Z6812,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3465⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4888,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1761,Z5867,Z1761,Z1761⟩,⟨(R u49 Z2688 49),(R Z7512 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3816⟩,⟨⟨(R u29 Z1044 29),Z5304,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1976,(R Z6198 u99 99),Z1976,Z1976⟩,⟨Z2986,(R (R Z7796 u64 64) u99 99),Z2986,Z2986⟩,Z4216⟩⟩,⟨⟨⟨Z180,(R (R Z4540 u56 56) u120 120),Z180,Z180⟩,⟨Z1360,(R (R Z5568 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u109 Z2319 109),(R Z6572 u99 99),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3293⟩,⟨⟨Z380,Z4782,Z380,Z380⟩,⟨(R Z1552 u78 78),(R (R Z5721 u56 56) u120 120),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2511 113),(R (R Z6855 u64 64) u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3618⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5219,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1830,Z5990,Z1830,Z1830⟩,⟨Z2779,(R (R Z7551 u64 64) u108 108),Z2779,Z2779⟩,Z3868⟩,⟨⟨Z1139,Z5433,Z1139,Z1139⟩,⟨(R (R Z2055 u39 39) u56 56),Z6350,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,(R u43 Z3011 43),Z4321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4387,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1196 u88 88),Z5462,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,Z6412,Z2156,Z2156⟩,Z3056⟩,⟨⟨Z276,(R (R Z4608 u56 56) u120 120),Z276,Z276⟩,⟨Z1420,Z5605,Z1420,Z1420⟩,⟨(R u109 Z2356 109),(R Z6632 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3323⟩,⟨⟨(R u14 Z477 14),(R (R Z4834 u56 56) u120 120),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1606,(R (R Z5779 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2555 113),(R (R Z7127 u64 64) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3715⟩,⟨⟨Z936,Z5248,Z936,Z936⟩,⟨Z1871,Z6038,Z1871,Z1871⟩,⟨(R u49 Z2895 49),(R (R Z7722 u64 64) u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4000⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4455 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1255 29),Z5501,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u43 Z2199 43),(R Z6502 u92 92),(R u43 Z2199 43),(R u43 Z2199 43)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z314,(R (R Z4694 u56 56) u120 120),Z314,Z314⟩,⟨(R u93 Z1488 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6682,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3413⟩,⟨⟨(R u76 Z541 76),Z4858,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1736,Z5816,Z1736,Z1736⟩,⟨(R u20 Z2648 20),(R (R Z7369 u64 64) u99 99),(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3762⟩,⟨⟨(R u20 Z998 20),(R (R Z5273 u56 56) u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1940,(R Z6098 u64 64),Z1940,Z1940⟩,⟨Z2967,(R Z7762 u64 64),Z2967,Z2967⟩,(R (R Z4036 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4511,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1328,Z5531,Z1328,Z1328⟩,⟨(R Z2268 u12 12),Z6538,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3209⟩,⟨⟨(R u103 Z346 103),Z4727,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1504 29),Z5701,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2493 49),(R (R Z6830 u92 92) u99 99),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3559⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4899 u56 56) u120 120),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1818,(R (R Z5871 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2731,(R Z7517 u92 92),Z2731,Z2731⟩,Z3823⟩,⟨⟨(R u93 Z1077 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R Z2024 u99 99) 103),Z6238,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2990,(R Z7811 u64 64),Z2990,Z2990⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4549,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1381,Z5578,Z1381,Z1381⟩,⟨(R u109 Z2323 109),(R Z6578 u99 99),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3300⟩,⟨⟨(R u80 Z388 80),Z4803,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u29 Z1557 29),(R (R Z5734 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),(R Z6867 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5224,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1834,Z5998,Z1834,Z1834⟩,⟨(R Z2783 u120 120),(R (R Z7587 u64 64) u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3876⟩,⟨⟨(R Z1144 u88 88),Z5440,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2061 103),Z6364,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3021,Z4335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4406 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1200,Z5470,Z1200,Z1200⟩,⟨Z2179,Z6420,Z2179,Z2179⟩,Z3072⟩,⟨⟨Z286,Z4616,Z286,Z286⟩,⟨(R u20 Z1428 20),(R (R Z5621 u56 56) u120 120),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u109 Z2361 109),(R Z6643 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3333⟩,⟨⟨(R u76 Z489 76),Z4838,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5785 u56 56) u120 120),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2575,(R Z7169 u64 64),Z2575,Z2575⟩,Z3722⟩,⟨⟨(R Z984 u84 84),(R (R Z5254 u56 56) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6052,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2933 113),(R (R Z7731 u64 64) u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4467,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1287 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2211 43),(R Z6510 u92 92),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3158⟩,⟨⟨(R u103 Z330 103),Z4704,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1492 93),(R (R Z5668 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2456 u64 64),(R Z6795 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3452⟩,⟨⟨(R Z564 u107 107),Z4869,(R Z564 u107 107),(R Z564 u107 107)⟩,⟨Z1751,(R (R Z5849 u56 56) u120 120),Z1751,Z1751⟩,⟨(R Z2675 u120 120),Z7386,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3769⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z5282,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1963,(R Z6142 u108 108),Z1963,Z1963⟩,⟨Z2975,(R Z7771 u99 99),Z2975,Z2975⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4520,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1351,(R (R Z5538 u56 56) u120 120),Z1351,Z1351⟩,⟨(R u45 Z2303 45),Z6546,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3237⟩,⟨⟨(R u24 Z356 24),Z4771,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u29 Z1509 29),Z5705,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2502 49),(R (R Z6838 u64 64) u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3575⟩,⟨⟨(R u80 Z755 80),Z4903,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1822,Z5962,Z1822,Z1822⟩,⟨Z2752,(R Z7524 u108 108),Z2752,Z2752⟩,Z3842⟩,⟨⟨(R u24 Z1098 24),Z5312,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u103 (R Z2028 u99 99) 103),(R Z6250 u92 92),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2994,(R (R Z7831 u64 64) u108 108),Z2994,Z2994⟩,(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4564,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1402,(R (R Z5582 u56 56) u120 120),Z1402,Z1402⟩,⟨(R u109 Z2328 109),(R Z6588 u99 99),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3309⟩,⟨⟨(R u80 Z397 80),Z4810,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u29 Z1567 29),(R (R Z5743 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),(R Z6931 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3645⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5233,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1838,Z6008,Z1838,Z1838⟩,⟨Z2802,(R Z7629 u64 64),Z2802,Z2802⟩,Z3881⟩,⟨⟨Z1148,Z5445,Z1148,Z1148⟩,⟨(R Z2082 u120 120),(R Z6376 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3032,(R (R Z4356 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4415,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5479,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R Z2185 u108 108),Z6428,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3089⟩,⟨⟨(R Z295 u78 78),(R (R Z4659 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1472 29),Z5645,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6651 u64 64) u108 108),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3351⟩,⟨⟨Z505,Z4846,Z505,Z505⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5800,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),(R Z7313 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3733⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z5259,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6066 u99 99),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2946,(R (R Z7740 u64 64) u99 99),Z2946,Z2946⟩,Z4013⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4479,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1307,Z5510,Z1307,Z1307⟩,⟨(R u43 Z2245 43),(R Z6518 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3183⟩,⟨⟨(R u103 Z335 103),(R (R Z4714 u56 56) u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1496 93),Z5679,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6805 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3458⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4875,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1756,(R (R Z5863 u56 56) u120 120),Z1756,Z1756⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z7490 u92 92),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,Z3799⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),Z5295,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1972,Z6180,Z1972,Z1972⟩,⟨Z2982,(R Z7785 u99 99),Z2982,Z2982⟩,Z4197⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4536,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1356 u92 92),Z5552,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2315 109),Z6560,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3260⟩,⟨⟨(R u24 Z365 24),Z4775,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1530 93),Z5714,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),(R Z6847 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3596⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5213,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1826,Z5978,Z1826,Z1826⟩,⟨Z2769,(R Z7537 u99 99),Z2769,Z2769⟩,Z3852⟩,⟨⟨(R u24 Z1108 24),(R (R Z5427 u56 56) u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2043,Z6272,Z2043,Z2043⟩,Z2999,Z4252⟩⟩,⟨⟨⟨(R u14 Z255 14),Z4584,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1408 u92 92),Z5587,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2332 45),(R (R Z6600 u64 64) u99 99),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u65 Z446 65),Z4817,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1581 93),(R (R Z5747 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),(R (R Z6991 u64 64) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3665⟩,⟨⟨(R u20 Z897 20),Z5238,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1860,Z6016,Z1860,Z1860⟩,⟨Z2828,(R (R Z7696 u64 64) u92 92),Z2828,Z2828⟩,Z3886⟩,⟨⟨(R u24 Z1155 24),Z5451,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2116 109),Z6384,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3046 u107 107),Z4364⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27813 ok27813)
