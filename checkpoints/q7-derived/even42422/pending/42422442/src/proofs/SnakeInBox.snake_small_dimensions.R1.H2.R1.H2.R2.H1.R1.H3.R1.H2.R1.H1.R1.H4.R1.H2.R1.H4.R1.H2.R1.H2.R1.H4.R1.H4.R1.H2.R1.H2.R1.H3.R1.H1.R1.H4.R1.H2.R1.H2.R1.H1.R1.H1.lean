import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s32900 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008900880973791267) (lf 972867686713983012) (lf 57349)) (node (lf 127554691580040) (lf 9298167906335885885470) (lf 127554691580040) (lf 127554691580040)) (node (lf 135804653084887) (lf 15033876576) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800691) (lf 1130522267014070342) (lf 8523800691) (lf 8523800691))) (node (node (lf 110512261111943) (lf 1144026468625399884) (lf 118754504278084) (lf 110512261111943)) (node (lf 9002857884217955877012) (lf 17047027838) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389369885) (lf 123159530176596) (lf 8389369885) (lf 8389369885)) (node (lf 141303419248833) (lf 1153002877594271752) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 7748434236364146507923) (lf 100067639001116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140750441922748) (lf 8265096202707324796972) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693605) (lf 85221547278348) (lf 7315693605) (lf 7315693605)) (node (lf 3227973) (lf 891789696731480076) (lf 3227973) (lf 3227973))) (node (node (lf 8191210140077751713934) (lf 94568603549726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15772246155) (lf 117659959459926) (lf 15772246155) (lf 15772246155)) (node (lf 69826438324271) (lf 891802896575283236) (lf 69826438324271) (lf 69826438324271)) (node (lf 3359103) (lf 81371108769812) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335443) (lf 1135014320159031342) (lf 140748629082150) (lf 1335443)) (node (lf 59926403915789) (lf 900815594260594734) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973401685) (lf 13691781196) (lf 5973401685) (lf 5973401685)) (node (lf 1144050110474928310) (lf 10402758736) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 42333143932933) (lf 1144037463741677664) (lf 8781623065464292442182) (lf 42333143932933)) (node (lf 1007679) (lf 7822203208151649861676) (lf 1007679) (lf 1007679)) (node (lf 8523604055) (lf 9298239994716249522262) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 74771354484744) (lf 3514795) (lf 3514795))) (node (node (lf 954862087519248516) (lf 1135007172125491228) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1630279) (lf 954862088726675502) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1130522263255973902) (lf 7986798663) (lf 7986798663)) (node (lf 3227987) (lf 1107962482066817036) (lf 3227987) (lf 3227987))) (node (node (lf 1400995) (lf 9297942726354516951070) (lf 1400995) (lf 1400995)) (node (lf 120960038027404) (lf 13691682892) (lf 120960038027404) (lf 120960038027404)) (node (lf 1144045712696983726) (lf 91269867536422) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 13087506460) (lf 747680006884605974) (lf 13087506460) (lf 13087506460)))) (node (node (node (lf 10000375941) (lf 139650057658494) (lf 118753162035248) (lf 10000375941)) (node (lf 96218744414351) (lf 1491112) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311374647496) (lf 1144030866470584404) (lf 119311374647496) (lf 119311374647496)) (node (lf 2056427) (lf 138004279427176) (lf 2056427) (lf 2056427))) (node (node (lf 112710479093893) (lf 9297870667660967264284) (lf 130849266565200) (lf 112710479093893)) (node (lf 2056347) (lf 918834391085056044) (lf 2056347) (lf 2056347)) (node (lf 17248821471) (lf 85221278613512) (lf 17248821471) (lf 17248821471)) (node (lf 3473693) (lf 8781541966586139164680) (lf 3473693) (lf 3473693))) (node (node (lf 963870386419851410) (lf 9371864809538799108124) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 40136939708425) (lf 918839888777412654) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 137998642053140) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195235) (lf 972855590743736334) (lf 3195235) (lf 3195235))) (node (node (lf 6641602578041397330052) (lf 963870386419318814) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16309215443) (lf 1144030865665278036) (lf 16309215443) (lf 16309215443)) (node (lf 140753663541480) (lf 108862053597232) (lf 140753663541480) (lf 140753663541480)) (node (lf 1135014319085289502) (lf 972859988790345750) (lf 1135014319085289502) (lf 1135014319085289502)))) (node (node (node (lf 10134560903) (lf 123158390112352) (lf 140753461166128) (lf 10134560903)) (node (lf 1466419) (lf 954873083440300104) (lf 1466419) (lf 1466419)) (node (lf 1826971) (lf 8855392028460266979400) (lf 1826971) (lf 1826971)) (node (lf 141304358953183) (lf 140754334679156) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 96217938911371) (lf 7527046286976412385308) (lf 1153052362060709992) (lf 96217938911371)) (node (lf 1564735) (lf 109962706092076) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 1130485979237498892) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 1107960283043561480) (lf 3326247) (lf 3326247))) (node (node (lf 1286299) (lf 783718704742776862) (lf 1286299) (lf 1286299)) (node (lf 57730333745161) (lf 117659421818926) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 1130512368188047382) (lf 16040943787) (lf 16040943787)) (node (lf 3342703) (lf 1153052356020912142) (lf 3342703) (lf 3342703))) (node (node (lf 100617059360903) (lf 8855355976573503766558) (lf 100617059360903) (lf 100617059360903)) (node (lf 134704738771093) (lf 123158188703840) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329415253) (lf 16844980292) (lf 68727329415253) (lf 68727329415253)) (node (lf 138549740724348) (lf 140748494602276) (lf 138549740724348) (lf 138549740724348))))) (node (node (node (node (lf 1106053) (lf 1135001675037114412) (lf 972868784883105830) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 783720904437121068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804250415255) (lf 1008922876978135124) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975260759) (lf 138001997725766) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 900812293645844612) (lf 15033172035) (lf 140753058463812) (lf 900812293645844612)) (node (lf 135801968418967) (lf 1008923975550238806) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101304989) (lf 131955757547606) (lf 15101304989) (lf 15101304989)) (node (lf 1157564758318907584) (lf 675614718144200712) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 5704491029) (lf 963869286773473308) (lf 5704491029) (lf 5704491029)) (node (lf 680003) (lf 9371909854331165917228) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 1130537656284774412) (lf 16443580645) (lf 16443580645)) (node (lf 3211591) (lf 891789697402585100) (lf 3211591) (lf 3211591))) (node (node (lf 1843359) (lf 8855211861385427648542) (lf 1843359) (lf 1843359)) (node (lf 59928551710733) (lf 112163072409676) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203907735787) (lf 972867689868099620) (lf 140203907735787) (lf 140203907735787)) (node (lf 13087604771) (lf 972858889278717972) (lf 13087604771) (lf 13087604771)))) (node (node (node (lf 872488965) (lf 109963243708488) (lf 1107976775717978150) (lf 872488965)) (node (lf 103365704237220) (lf 1144009974139043886) (lf 103365704237220) (lf 103365704237220)) (node (lf 53332287332425) (lf 1135019269169315916) (lf 53332287332425) (lf 53332287332425)) (node (lf 974953) (lf 138005084799056) (lf 974953) (lf 974953))) (node (node (lf 10537246859) (lf 756691609286066204) (lf 140750776795206) (lf 10537246859)) (node (lf 1548459) (lf 9371729710346070769708) (lf 1548459) (lf 1548459)) (node (lf 17114603743) (lf 698134917183275016) (lf 17114603743) (lf 17114603743)) (node (lf 3227913) (lf 140746615554056) (lf 3227913) (lf 3227913))) (node (node (lf 2080563207) (lf 954868684588482588) (lf 2080563207) (lf 2080563207)) (node (lf 12027736550504384708614) (lf 1135006073821823022) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 1130534357884059662) (lf 16577798375) (lf 16577798375)) (node (lf 3359063) (lf 7969669057857863204878) (lf 3359063) (lf 3359063))) (node (node (lf 1315106069726666786) (lf 918833290633904158) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 62128917192781) (lf 1080976072835465292) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946225) (lf 137999850012710) (lf 62129856946225) (lf 62129856946225)) (node (lf 1135014318951071772) (lf 1071939182068629526) (lf 1135014318951071772) (lf 1135014318951071772)))) (node (node (node (lf 1105927) (lf 112163273752652) (lf 134148203872304) (lf 1105927)) (node (lf 855780147877691534) (lf 131953610522736) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 761939) (lf 1135030264285593696) (lf 761939) (lf 761939)) (node (lf 14020088513050138345532) (lf 140754334580840) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1171471) (lf 105564391833628) (lf 1108016358136594512) (lf 1171471)) (node (lf 8389107757) (lf 1008906383632629804) (lf 8389107757) (lf 8389107757)) (node (lf 17248821465) (lf 85221278842888) (lf 17248821465) (lf 17248821465)) (node (lf 3408159) (lf 1044909887320621064) (lf 3408159) (lf 3408159))) (node (node (lf 188437) (lf 131951865233436) (lf 188437) (lf 188437)) (node (lf 57730333745223) (lf 1080969475363045422) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789388457) (lf 85222084149268) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342691) (lf 7969885230639977381902) (lf 3342691) (lf 3342691))) (node (node (lf 8412526040113556504708) (lf 1144014371514466334) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 64327135158293) (lf 1144031965176905814) (lf 64327135158293) (lf 64327135158293)) (node (lf 17181843688) (lf 138003205521456) (lf 17181843688) (lf 17181843688)) (node (lf 12080971939) (lf 8560262110191096102934) (lf 12080971939) (lf 12080971939)))) (node (node (node (lf 11208351879) (lf 918844288233209928) (lf 108858899480644) (lf 11208351879)) (node (lf 16308936883) (lf 1144024267790205000) (lf 16308936883) (lf 16308936883)) (node (lf 2056395) (lf 139651667968076) (lf 2056395) (lf 2056395)) (node (lf 9445881521099733975230) (lf 630578719991365640) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1171597) (lf 8855211860285916020764) (lf 1171597) (lf 1171597)) (node (lf 12953575607) (lf 112161729380396) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 85221546786828) (lf 1990891) (lf 1990891)) (node (lf 3178801) (lf 666609715228344332) (lf 3178801) (lf 3178801))) (node (node (lf 1286173) (lf 11275583518) (lf 1286173) (lf 1286173)) (node (lf 128107668906121) (lf 139649654702126) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792478797) (lf 85222218366998) (lf 68726792478797) (lf 68726792478797)) (node (lf 3408249) (lf 675621315213967380) (lf 3408249) (lf 3408249))) (node (node (lf 6715398561535624495238) (lf 117658348077086) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1098997070630109332) (lf 13423263816) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 139104664576181) (lf 138004279394372) (lf 139104664576181) (lf 139104664576181)) (node (lf 878297596391964716) (lf 140748494766116) (lf 878297596391964716) (lf 878297596391964716))))) (node (node (node (node (lf 1597573) (lf 100067235446819) (lf 972868784883269670) (lf 1597573)) (node (lf 11745452171) (lf 918828893258481708) (lf 11745452171) (lf 11745452171)) (node (lf 8191327264458147414166) (lf 1008923976489762902) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310323415) (lf 1130537660177088582) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11476770955) (lf 17047249022) (lf 1044943972181082182) (lf 11476770955)) (node (lf 855784546461073558) (lf 1135030262674980960) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980353229) (lf 138553498501216) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 738665111048454152) (lf 3195139) (lf 3195139))) (node (node (lf 99516339626117) (lf 1144013271868620828) (lf 99516339626117) (lf 99516339626117)) (node (lf 46734412161093) (lf 9298239971626505338924) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 738675560569667598) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 972854491232206860) (lf 3244363) (lf 3244363))) (node (node (lf 1843393) (lf 819750800296624158) (lf 1843393) (lf 1843393)) (node (lf 59928551661581) (lf 123158188687456) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735727) (lf 137999716024356) (lf 140203907735727) (lf 140203907735727)) (node (lf 878296495806578716) (lf 1153040261795479572) (lf 878296495806578716) (lf 878296495806578716)))) (node (node (node (lf 2483134469) (lf 1597620) (lf 118753161936944) (lf 2483134469)) (node (lf 103365704188044) (lf 112162267005004) (lf 103365704188044) (lf 103365704188044)) (node (lf 6510288969) (lf 15033958496) (lf 6510288969) (lf 6510288969)) (node (lf 958553) (lf 1130531064315183192) (lf 958553) (lf 958553))) (node (node (lf 112710479093899) (lf 819742004069253148) (lf 1071975465952673872) (lf 112710479093899)) (node (lf 1564843) (lf 12081004588) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 1130493675550572552) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 1044909887320522760) (lf 3244301) (lf 3244301))) (node (node (lf 118208171532435) (lf 1144019868938387484) (lf 118208171532435) (lf 118208171532435)) (node (lf 963880284776317062) (lf 918834391219273774) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911047) (lf 1130485979774369812) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 747675608838094862) (lf 3318163) (lf 3318163))) (node (node (lf 95119098552453) (lf 1008905283181477918) (lf 95119098552453) (lf 95119098552453)) (node (lf 1513271053890756680) (lf 14362771542) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129722695761) (lf 137999850242086) (lf 62129722695761) (lf 62129722695761)) (node (lf 878297595452440606) (lf 82468741349398) (lf 878297595452440606) (lf 878297595452440606)))) (node (node (node (lf 4764803079) (lf 139651064447102) (lf 1108004263508508720) (lf 4764803079)) (node (lf 1071961176664227982) (lf 116561118822484) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827037) (lf 112163608428616) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345000124) (lf 135250333057132) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1215997189164187654) (lf 1008898685977493532) (lf 8781695132953935151192) (lf 1215997189164187654)) (node (lf 12953559197) (lf 918839888643194924) (lf 12953559197) (lf 12953559197)) (node (lf 876647) (lf 1130537656016338952) (lf 876647) (lf 876647)) (node (lf 3195173) (lf 1107960283043332104) (lf 3195173) (lf 3195173))) (node (node (lf 729111) (lf 9371900838335818137628) (lf 729111) (lf 729111)) (node (lf 57729796874309) (lf 7822320302841473335342) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110461608) (lf 1130538756333289492) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3342697) (lf 78072573984782) (lf 3342697) (lf 3342697))) (node (node (lf 10847144907794593103878) (lf 963875883977457694) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102762089264516544363790356) (lf 1135039059573309552) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 16845209648) (lf 16577896691) (lf 16577896691)) (node (lf 109964250382408) (lf 1153049058022850582) (lf 109964250382408) (lf 109964250382408)))) (node (node (node (lf 13356032135) (lf 1135017070347386952) (lf 118753162035268) (lf 13356032135)) (node (lf 99517816152213) (lf 1008918477992099916) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510321749) (lf 8855401037858544992332) (lf 6510321749) (lf 6510321749)) (node (lf 141304359002337) (lf 1152999579059339272) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1204243) (lf 864786796436111388) (lf 1204243) (lf 1204243)) (node (lf 12819292319) (lf 9298077842039919706156) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 891797947766325260) (lf 1990819) (lf 1990819)) (node (lf 3326259) (lf 7305649320498383061004) (lf 3326259) (lf 3326259))) (node (node (lf 10537312397) (lf 1134999475678314526) (lf 10537312397) (lf 10537312397)) (node (lf 1044953874296258696) (lf 8855401021365870575662) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129722466349) (lf 1130538756467507222) (lf 62129722466349) (lf 62129722466349)) (node (lf 3219847) (lf 747678907372978196) (lf 3219847) (lf 3219847))) (node (node (lf 8486322024707295297670) (lf 139648580960286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 65426915254343) (lf 13691699276) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664330421) (lf 138004682096708) (lf 139104664330421) (lf 139104664330421)) (node (lf 107214598930476) (lf 1153030367264423972) (lf 107214598930476) (lf 107214598930476))))) (node (node (node (node (lf 1597575) (lf 11677319203) (lf 972868784883367974) (lf 1597575)) (node (lf 1417261) (lf 1135001675372658732) (lf 1417261) (lf 1417261)) (node (lf 9076798001593970114710) (lf 1135030263614505056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050111280365782) (lf 118757658394704) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 7453250302387237781643) (lf 1008923977362178134) (lf 1107994367903793222) (lf 7453250302387237781643)) (node (lf 1107989974220062870) (lf 810743601981407276) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826911) (lf 139654889193596) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 7305658325498614562824) (lf 3350935) (lf 3350935))) (node (node (lf 810733704834072708) (lf 12215091228) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 97926090784102505085681668) (lf 105565197287470) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274535) (lf 137998239137806) (lf 7047274535) (lf 7047274535)) (node (lf 3211601) (lf 8560262104693537964044) (lf 3211601) (lf 3211601))) (node (node (lf 352291) (lf 7822203200455068467230) (lf 352291) (lf 352291)) (node (lf 14765629642) (lf 918844287226576968) (lf 14765629642) (lf 14765629642)) (node (lf 9372026984762366017710) (lf 1130538757407031332) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 107215269888028) (lf 738672807629848598) (lf 107215269888028) (lf 107215269888028)))) (node (node (node (lf 4630814725) (lf 123157383241824) (lf 972886377069330480) (lf 4630814725)) (node (lf 61026184060943) (lf 138550546071676) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311441764553) (lf 963886881375436884) (lf 119311441764553) (lf 119311441764553)) (node (lf 1040507) (lf 1130538760896692312) (lf 1040507) (lf 1040507))) (node (node (lf 11611119757) (lf 7822131141761518780444) (lf 127550597431376) (lf 11611119757)) (node (lf 1466523) (lf 1080962878159061036) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 85221278515208) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424537) (lf 891787498379329544) (lf 3424537) (lf 3424537))) (node (node (lf 118209782210711) (lf 7822338307344378200092) (lf 118209782210711) (lf 118209782210711)) (node (lf 1646665) (lf 1008906383766847534) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 85222083821588) (lf 15503777959) (lf 15503777959)) (node (lf 3473761) (lf 972855590743572494) (lf 3473761) (lf 3473761))) (node (node (lf 125905424130181) (lf 105565331374110) (lf 125905424130181) (lf 125905424130181)) (node (lf 102158438002440724053245970) (lf 17047126142) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577312605488510992464) (lf 1130538757541249062) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 10603749406) (lf 891795194960723990) (lf 10603749406) (lf 10603749406)))) (node (node (node (lf 2617434119) (lf 1572931) (lf 140753058463792) (lf 2617434119)) (node (lf 1369155862660497452) (lf 138551351378044) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1810587) (lf 117661166649416) (lf 1810587) (lf 1810587)) (node (lf 14093884496544902529118) (lf 1130537662861443182) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11745222795) (lf 6420241642551826022428) (lf 1153056759033544792) (lf 11745222795)) (node (lf 16980091061) (lf 1080969475228827692) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 1130481581190922252) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 8781623031379431981064) (lf 3162407) (lf 3162407))) (node (node (lf 729097) (lf 9298239962830412316700) (lf 729097) (lf 729097)) (node (lf 57729259970569) (lf 8855355985369596788782) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992018976014504) (lf 1130494776001740822) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3309933) (lf 8781623034677966864398) (lf 3309933) (lf 3309933))) (node (node (lf 96218610196615) (lf 109961766567966) (lf 96218610196615) (lf 96218610196615)) (node (lf 119311307530389) (lf 112163072426060) (lf 119311307530389) (lf 119311307530389)) (node (lf 16309182643) (lf 17181925424) (lf 16309182643) (lf 16309182643)) (node (lf 116561320149076) (lf 7969741127546529169444) (lf 116561320149076) (lf 116561320149076)))) (node (node (node (lf 4899020805) (lf 1008918477656555596) (lf 134148203872324) (lf 4899020805)) (node (lf 846776247694688404) (lf 14228455508) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8389369941) (lf 9298167931624653324364) (lf 8389369941) (lf 8389369941)) (node (lf 141304358772929) (lf 7305577260705321746440) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10134659219) (lf 7895990175650529263644) (lf 10134659219) (lf 10134659219)) (node (lf 17114325151) (lf 123156845821996) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 972862741059141644) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 891789696731316236) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777399830) (lf 819749700784979998) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5167996939) (lf 9372080992216517935150) (lf 5167996939) (lf 5167996939)) (node (lf 110016824881924623630630988) (lf 90170355744804) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3441021) (lf 891794094777991188) (lf 3441021) (lf 3441021))) (node (node (lf 128104447385737) (lf 9371900839435329765406) (lf 128104447385737) (lf 128104447385737)) (node (lf 65426780905495) (lf 1135019268498227276) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513849524) (lf 17181925444) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 918841537910636588) (lf 1071946878650286116) (lf 918841537910636588) (lf 918841537910636588)))))) (node (node (node (node (node (lf 90119) (lf 1008900885470511148) (lf 8781623046772594769956) (lf 90119)) (node (lf 127554691563656) (lf 9298239963929923944478) (lf 127554691563656) (lf 127554691563656)) (node (lf 122610110881943) (lf 16107618416) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 1044943975603830854) (lf 8523800679) (lf 8523800679))) (node (node (lf 11342520453) (lf 14228676692) (lf 1071975465952673860) (lf 11342520453)) (node (lf 1098981675319459988) (lf 1008922876038611028) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101305045) (lf 131955623329876) (lf 15101305045) (lf 15101305045)) (node (lf 1157564759124345056) (lf 675614714117668872) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1220629) (lf 105565197139996) (lf 1220629) (lf 1220629)) (node (lf 565315) (lf 9298113870836938735660) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 137998105411596) (lf 7852564549) (lf 7852564549)) (node (lf 3293509) (lf 76971183210508) (lf 3293509) (lf 3293509))) (node (node (lf 1302685) (lf 7822194193255813709854) (lf 1302685) (lf 1302685)) (node (lf 1053954476615417994) (lf 123157517598816) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826438291503) (lf 1130512369127571492) (lf 69826438291503) (lf 69826438291503)) (node (lf 3383707) (lf 140747421024276) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 1144021519413788718) (lf 8560262118987189125158) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 11678318638) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510288983) (lf 954875284074168396) (lf 6510288983) (lf 6510288983)) (node (lf 9372058511608756486326) (lf 16845209680) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 42334217805837) (lf 1135039060579942512) (lf 1153040265150922822) (lf 42334217805837)) (node (lf 94905178124558540946620442) (lf 7895990184446622285868) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 9372026971011221946454) (lf 6376054815) (lf 6376054815)) (node (lf 3383707) (lf 891787497708060680) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 1144014371380248604) (lf 1237015) (lf 1237015)) (node (lf 12027664485213765386246) (lf 963869287981432878) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798631) (lf 1130531059349127182) (lf 7986798631) (lf 7986798631)) (node (lf 3342675) (lf 140746884481036) (lf 3342675) (lf 3342675))) (node (node (lf 1466531) (lf 9371729702649489375262) (lf 1466531) (lf 1466531)) (node (lf 14765629580) (lf 954875283268862028) (lf 14765629580) (lf 14765629580)) (node (lf 1974385) (lf 137999849914406) (lf 1974385) (lf 1974385)) (node (lf 954870333855924252) (lf 8781397859094644441110) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 11074117765) (lf 139651064430718) (lf 127550328799280) (lf 11074117765)) (node (lf 131403384971431) (lf 116560447733844) (lf 131403384971431) (lf 131403384971431)) (node (lf 123159866687688) (lf 1080981571198910550) (lf 123159866687688) (lf 123159866687688)) (node (lf 2072701) (lf 1130534363923857512) (lf 2072701) (lf 2072701))) (node (node (lf 112711552835717) (lf 9371657643955939688476) (lf 134148204101712) (lf 112711552835717)) (node (lf 9224227824150015983770) (lf 12215222316) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345474265) (lf 137997836746760) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490077) (lf 9002902895471056437256) (lf 3490077) (lf 3490077))) (node (node (lf 963870385950048390) (lf 116558702215196) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 48933703852103) (lf 12886327342) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789404841) (lf 972862741596012564) (lf 132506789404841) (lf 132506789404841)) (node (lf 3228003) (lf 1044913185855406094) (lf 3228003) (lf 3228003))) (node (node (lf 8412526040113757855906) (lf 1008906382693105694) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14430134419) (lf 1008923976355545174) (lf 14430134419) (lf 14430134419)) (node (lf 16175186152) (lf 138001997414448) (lf 16175186152) (lf 16175186152)) (node (lf 1144021518340046878) (lf 1044917583902015510) (lf 1144021518340046878) (lf 1144021518340046878)))) (node (node (node (lf 11208302727) (lf 131954483134576) (lf 108857020432452) (lf 11208302727)) (node (lf 1378164161560985618) (lf 1008916278968844360) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1728715) (lf 8265105225299742343240) (lf 1728715) (lf 1728715)) (node (lf 141304358887647) (lf 140754334695542) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 96217938911367) (lf 94568469331996) (lf 1108016358136594540) (lf 96217938911367)) (node (lf 4228243487) (lf 8265042159511796252716) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 738675560435449868) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 140746616045576) (lf 3244331) (lf 3244331))) (node (node (lf 1302683) (lf 100066833711134) (lf 1302683) (lf 1302683)) (node (lf 128107668906183) (lf 123156980039726) (lf 128107668906183) (lf 128107668906183)) (node (lf 15772246187) (lf 137998776270870) (lf 15772246187) (lf 15772246187)) (node (lf 3457393) (lf 675621311187435540) (lf 3457393) (lf 3457393))) (node (node (lf 127005875364007) (lf 9298077834343338311710) (lf 127005875364007) (lf 127005875364007)) (node (lf 1098999269854716114) (lf 131954281726064) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 8389566565) (lf 118757658394692) (lf 8389566565) (lf 8389566565)) (node (lf 138551552704636) (lf 891802890871013412) (lf 138551552704636) (lf 138551552704636))))) (node (node (node (node (lf 1138821) (lf 1135014320024813612) (lf 140748628820006) (lf 1138821)) (node (lf 11745468587) (lf 98967590600748) (lf 11745468587) (lf 11745468587)) (node (lf 118211661586583) (lf 1080980471016194132) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421719) (lf 1071965573368102982) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1006739467) (lf 15033983072) (lf 135247849947204) (lf 1006739467)) (node (lf 105015642742935) (lf 1135024765116842070) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804045) (lf 138552827412566) (lf 14832804045) (lf 14832804045)) (node (lf 1157563658807279808) (lf 9076473698983914684424) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 99516339626131) (lf 1008905283047260188) (lf 99516339626131) (lf 99516339626131)) (node (lf 1630403) (lf 8855446056262632734764) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 1107970729880502284) (lf 15638241445) (lf 15638241445)) (node (lf 3227975) (lf 7969885229540465754124) (lf 3227975) (lf 3227975))) (node (node (lf 15101075615) (lf 9297933719155262193694) (lf 15101075615) (lf 15101075615)) (node (lf 59928820162629) (lf 1573044) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192090799) (lf 1130522264732368932) (lf 132507192090799) (lf 132507192090799)) (node (lf 878288799225069596) (lf 1044916484390387732) (lf 878288799225069596) (lf 878288799225069596)))) (node (node (node (lf 2483101701) (lf 109964250480712) (lf 1153052357631524902) (lf 2483101701)) (node (lf 95119165653132) (lf 12215287976) (lf 95119165653132) (lf 95119165653132)) (node (lf 6510288981) (lf 1144026468424073292) (lf 6510288981) (lf 6510288981)) (node (lf 974937) (lf 138005219033168) (lf 974937) (lf 974937))) (node (node (lf 11610988683) (lf 6346391615862070296604) (lf 1153056757825585222) (lf 11610988683)) (node (lf 1548443) (lf 105565197271084) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 1130481580922486792) (lf 17114587351) (lf 17114587351)) (node (lf 3293449) (lf 891787497708224520) (lf 3293449) (lf 3293449))) (node (node (lf 5838725143) (lf 963875883843239964) (lf 5838725143) (lf 5838725143)) (node (lf 127008023060679) (lf 1144013273076580398) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 1130537656418992142) (lf 15638257863) (lf 15638257863)) (node (lf 3424599) (lf 8781325797102559870990) (lf 3424599) (lf 3424599))) (node (node (lf 10773348923200854310916) (lf 12080889886) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62128917192777) (lf 1135019268364009548) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 1130522264866586662) (lf 62129856913489) (lf 62129856913489)) (node (lf 1144021518205829148) (lf 1107967979624464406) (lf 1144021518205829148) (lf 1144021518205829148)))) (node (node (node (lf 1006706695) (lf 1490979) (lf 17180524592) (lf 1006706695)) (node (lf 1071961176664260774) (lf 138550680289404) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 761931) (lf 1135039060378615920) (lf 761931) (lf 761931)) (node (lf 141304224719069) (lf 130852286480492) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 25840603750411) (lf 900812294920405020) (lf 140753461166160) (lf 25840603750411)) (node (lf 8389107741) (lf 1080963977670688812) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564942040) (lf 137997836976136) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440927) (lf 74774039101448) (lf 3440927) (lf 3440927))) (node (node (lf 5972877333) (lf 138548935098396) (lf 5972877333) (lf 5972877333)) (node (lf 48933166964745) (lf 1135012670891589678) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108474212521) (lf 137998642282516) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178857) (lf 1153030365788028942) (lf 3178857) (lf 3178857))) (node (node (lf 1368103) (lf 918839887703670814) (lf 1368103) (lf 1368103)) (node (lf 64327403610181) (lf 1080987067951743072) (lf 64327403610181) (lf 64327403610181)) (node (lf 1990771) (lf 127553751547952) (lf 1990771) (lf 1990771)) (node (lf 13087719592) (lf 8781623039076013375510) (lf 13087719592) (lf 13087719592)))) (node (node (node (lf 13355835527) (lf 13423108168) (lf 1071965570347876420) (lf 13355835527)) (node (lf 12282388627) (lf 13691584588) (lf 12282388627) (lf 12282388627)) (node (lf 1663131) (lf 7896161338824648720460) (lf 1663131) (lf 1663131)) (node (lf 9445881521099197104318) (lf 639585918440816648) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1171593) (lf 9371720694350722990108) (lf 1171593) (lf 1171593)) (node (lf 12953575599) (lf 7896125292435443646508) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 137998104920076) (lf 1925315) (lf 1925315)) (node (lf 3211569) (lf 1153002877862707212) (lf 3211569) (lf 3211569))) (node (node (lf 10478164980977407000588) (lf 954855490583167006) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 127557845983430) (lf 8855392014166615818286) (lf 127557845983430) (lf 127557845983430)) (node (lf 68726792478765) (lf 137998776500246) (lf 68726792478765) (lf 68726792478765)) (node (lf 3424633) (lf 1153003977911222292) (lf 3424633) (lf 3424633))) (node (node (lf 8486322024707362447522) (lf 123155906297886) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1098999269653364884) (lf 963880283634581576) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 134706483601589) (lf 10402758724) (lf 134706483601589) (lf 134706483601589)) (node (lf 98967589584931) (lf 891802891542118436) (lf 98967589584931) (lf 98967589584931))))) (node (node (node (node (lf 1138823) (lf 107214598946862) (lf 1044926379994939430) (lf 1138823)) (node (lf 15772016811) (lf 954857690277511212) (lf 15772016811) (lf 15772016811)) (node (lf 9076798002144061571222) (lf 1080981570527821910) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323383) (lf 1130538759688732742) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 13624254603) (lf 1008922877850550356) (lf 108858899562566) (lf 13624254603)) (node (lf 1107989974220161190) (lf 1144037461929738336) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832738461) (lf 139653010145376) (lf 14832738461) (lf 14832738461)) (node (lf 3227907) (lf 7969732104954111623176) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670533) (lf 105565331357724) (lf 117108525670533) (lf 117108525670533)) (node (lf 55531042086981) (lf 9372026947921477763116) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449944167) (lf 1130493675953225742) (lf 7449944167) (lf 7449944167)) (node (lf 3457357) (lf 1044912086343876620) (lf 3457357) (lf 3457357))) (node (node (lf 123158188507292) (lf 864786796570329118) (lf 123158188507292) (lf 123158188507292)) (node (lf 100344827939109294114947140) (lf 131954281709680) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773485231) (lf 1071946881670430756) (lf 140203773485231) (lf 140203773485231)) (node (lf 878297595318222876) (lf 1153049057888632852) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 4630618117) (lf 116561320247380) (lf 130849266237488) (lf 4630618117)) (node (lf 1433647) (lf 1474728) (lf 1433647) (lf 1433647)) (node (lf 794713) (lf 16107700336) (lf 794713) (lf 794713)) (node (lf 860249) (lf 138003205685336) (lf 860249) (lf 860249))) (node (node (lf 10537246853) (lf 864778000342958108) (lf 1098997064119550032) (lf 10537246853)) (node (lf 1564827) (lf 954862088592457772) (lf 1564827) (lf 1564827)) (node (lf 12986944728738600517712) (lf 1130494775062216712) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293453) (lf 74774039003144) (lf 3293453) (lf 3293453))) (node (node (lf 118209782145171) (lf 7822320292945868685340) (lf 118209782145171) (lf 118209782145171)) (node (lf 1035937878814244998) (lf 12215238702) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911015) (lf 1130494775867523092) (lf 16040911015) (lf 16040911015)) (node (lf 3375457) (lf 7969741115451901263886) (lf 3375457) (lf 3375457))) (node (node (lf 125905692598437) (lf 1080962877219536926) (lf 125905692598437) (lf 125905692598437)) (node (lf 12396716473473078755400) (lf 15033860192) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722695729) (lf 1071947981182058534) (lf 62129722695729) (lf 62129722695729)) (node (lf 98966986539038) (lf 1044917583901917206) (lf 98966986539038) (lf 98966986539038)))) (node (node (node (lf 1543626759) (lf 112163273834572) (lf 140751984590896) (lf 1543626759)) (node (lf 8781505959233624260750) (lf 117660630450262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810643) (lf 7822338331533634011208) (lf 1810643) (lf 1810643)) (node (lf 1153060609606779068) (lf 138005219033196) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1215997190170861578) (lf 1080956280015552540) (lf 1153049062452035672) (lf 1215997190170861578)) (node (lf 16980123837) (lf 12886310956) (lf 16980123837) (lf 16980123837)) (node (lf 843811) (lf 1130538755527983112) (lf 843811) (lf 843811)) (node (lf 3227941) (lf 140746615816200) (lf 3227941) (lf 3227941))) (node (node (lf 172041) (lf 8855401011470265925660) (lf 172041) (lf 172041)) (node (lf 44535120437257) (lf 8855337970971087274030) (lf 44535120437257) (lf 44535120437257)) (node (lf 8855486620552901755048) (lf 140747891441684) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178861) (lf 1071934784022380558) (lf 3178861) (lf 3178861))) (node (node (lf 1324114368157466630) (lf 1080969474289303582) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 102762974726248130400632852) (lf 1144046258828066928) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662547) (lf 138004682096688) (lf 16443662547) (lf 16443662547)) (node (lf 112161460944931) (lf 1107967979624955926) (lf 112161460944931) (lf 112161460944931)))) (node (node (node (lf 7305658333200028598407) (lf 1144024269602144328) (lf 127550328799300) (lf 7305658333200028598407)) (node (lf 134702322573477) (lf 1080976072030158924) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510321741) (lf 9298122895628379537484) (lf 6510321741) (lf 6510321741)) (node (lf 141304359002305) (lf 5534689829625983565832) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1543675923) (lf 7527055294175667142684) (lf 1543675923) (lf 1543675923)) (node (lf 17114325175) (lf 9371864818334892130348) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 1130512367516958732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 738667310071709708) (lf 3359035) (lf 3359035))) (node (node (lf 8117414155484147122316) (lf 1144006674933071902) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1044953874296258696) (lf 9298122879135705120814) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792429645) (lf 140747891458070) (lf 68726792429645) (lf 68726792429645)) (node (lf 3375485) (lf 81368424251412) (lf 3375485) (lf 3375485))) (node (node (lf 92919941079177) (lf 7896161313535881281566) (lf 92919941079177) (lf 92919941079177)) (node (lf 48934106488855) (lf 963882482657837132) (lf 48934106488855) (lf 48934106488855)) (node (lf 134705544077493) (lf 138005084799044) (lf 134705544077493) (lf 134705544077493)) (node (lf 107215270019116) (lf 972867685371740196) (lf 107215270019116) (lf 107215270019116))))) (node (node (node (node (lf 1204363) (lf 13087653934) (lf 1044926379995037734) (lf 1204363)) (node (lf 26941055082509) (lf 1144008874627416108) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777753) (lf 1135039059707527280) (lf 1777753) (lf 1777753)) (node (lf 1144050111280365750) (lf 138003205521488) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1155085) (lf 1135024766928781398) (lf 140750776565830) (lf 1155085)) (node (lf 9076653868811560468630) (lf 819750801236148268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338135) (lf 8265105231896812109908) (lf 6510338135) (lf 6510338135)) (node (lf 3416479) (lf 747672310303211528) (lf 3416479) (lf 3416479))) (node (node (lf 954848892909928580) (lf 954863187030343708) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97926681079912863791333380) (lf 900818893198131246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 137998239301646) (lf 7986864231) (lf 7986864231)) (node (lf 3244369) (lf 972854492574449676) (lf 3244369) (lf 3244369))) (node (node (lf 417827) (lf 7895990176750040891422) (lf 417827) (lf 417827)) (node (lf 120960038027404) (lf 13423247432) (lf 120960038027404) (lf 120960038027404)) (node (lf 1080995317913796782) (lf 140748495478820) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 900827138327379996) (lf 9076536757075279380502) (lf 900827138327379996) (lf 900827138327379996)))) (node (node (node (lf 9463472261) (lf 123158390014048) (lf 108858899480624) (lf 9463472261)) (node (lf 61026049810447) (lf 12886393000) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709622509769) (lf 1008922877649223764) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072827) (lf 140751985139800) (lf 2072827) (lf 2072827))) (node (node (lf 13758603405) (lf 7895918118056491204636) (lf 1071984262045827152) (lf 13758603405)) (node (lf 2056371) (lf 1135006073687605292) (lf 2056371) (lf 2056371)) (node (lf 1585320401457315920) (lf 137997836648456) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375389) (lf 7969885227341442498568) (lf 3375389) (lf 3375389))) (node (node (lf 118209782145159) (lf 7896125283639350624284) (lf 118209782145159) (lf 118209782145159)) (node (lf 44535120453701) (lf 1080963977804906542) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 137998641954836) (lf 1908841) (lf 1908841)) (node (lf 3490145) (lf 140747018207246) (lf 3490145) (lf 3490145))) (node (node (lf 99517413499013) (lf 918834390145531934) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430150867) (lf 963886880570130516) (lf 14430150867) (lf 14430150867)) (node (lf 13577312605488510795824) (lf 140754334040102) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 13087522846) (lf 7969885235038023893014) (lf 13087522846) (lf 13087522846)))) (node (node (node (lf 4764917767) (lf 1597632) (lf 130849266565168) (lf 4764917767)) (node (lf 1369155862660497452) (lf 139650863005822) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1827027) (lf 123158724870216) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902398014) (lf 1130538762373087342) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671480967) (lf 810742501396021276) (lf 1071984262045859944) (lf 10671480967)) (node (lf 12684992669) (lf 1135012670757371948) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 698139315498287116) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 9002983960264349253640) (lf 3211559) (lf 3211559))) (node (node (lf 1261056275651919880) (lf 9372026939125384740892) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 57730333810761) (lf 9298077843139431333934) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925227) (lf 137998776008726) (lf 1925227) (lf 1925227)) (node (lf 3162479) (lf 1153040261392826382) (lf 3162479) (lf 3162479))) (node (node (lf 127005338443943) (lf 112160789856286) (lf 127005338443943) (lf 127005338443943)) (node (lf 134704470319253) (lf 1573046) (lf 134704470319253) (lf 134704470319253)) (node (lf 9224480056519836713138) (lf 108862053597252) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 123156577935456) (lf 891802890870849572) (lf 123156577935456) (lf 123156577935456)))) (node (node (node (lf 1188989884648439812) (lf 1008918479804039244) (lf 135247849717828) (lf 1188989884648439812)) (node (lf 1098981675319574692) (lf 14362673238) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6241820701) (lf 9298239989218691383372) (lf 6241820701) (lf 6241820701)) (node (lf 141304224686305) (lf 666607517010395144) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 14161191059) (lf 8855220867485170778140) (lf 14161191059) (lf 14161191059)) (node (lf 9371810785588483047582) (lf 131952938975276) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258149) (lf 1130522263121756172) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 76971183046668) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613777399822) (lf 864785697058684958) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12175328511995280900106) (lf 12886393012) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 110016382146554406048989228) (lf 137999715532836) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3473789) (lf 81369229721620) (lf 3473789) (lf 3473789))) (node (node (lf 92919873962120) (lf 8855401012569777553438) (lf 92919873962120) (lf 92919873962120)) (node (lf 103366625961301253300994070) (lf 1144026467752984652) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1103514964915290292) (lf 108862053679174) (lf 1103514964915290292) (lf 1103514964915290292)) (node (lf 11543085091) (lf 1098968476817162276) (lf 11543085091) (lf 11543085091)))))) (node (node (node (node (node (lf 548871) (lf 1008913530458210348) (lf 1107975676206350372) (lf 548871)) (node (lf 1400875) (lf 9372026940224896368670) (lf 1400875) (lf 1400875)) (node (lf 135804250415303) (lf 16912924796) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 1130531063107223622) (lf 8523800663) (lf 8523800663))) (node (node (lf 13490004101) (lf 14362001443) (lf 1098997064119550020) (lf 13490004101)) (node (lf 100617327796375) (lf 1080980470076670036) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305037) (lf 139652204838996) (lf 15101305037) (lf 15101305037)) (node (lf 1157564759124345024) (lf 675614716265152520) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 1946329107) (lf 918833290499686428) (lf 1946329107) (lf 1946329107)) (node (lf 581699) (lf 9371900847131911159852) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1071941932861472780) (lf 7852564517) (lf 7852564517)) (node (lf 3342661) (lf 972854491232108556) (lf 3342661) (lf 3342661))) (node (node (lf 12953313437) (lf 7895981169550786134046) (lf 12953313437) (lf 12953313437)) (node (lf 1679437) (lf 138550680387708) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332567834670) (lf 90170356006948) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3408255) (lf 891794095449096212) (lf 3408255) (lf 3408255)))) (node (node (node (lf 7158066364012550996100) (lf 12215287971) (lf 8781623047872106397734) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 1008901985317683246) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510288983) (lf 963882483328925772) (lf 6510288983) (lf 6510288983)) (node (lf 7986913369) (lf 130852286480464) (lf 7986913369) (lf 7986913369))) (node (node (lf 9887797112474035109892) (lf 1144046259834699888) (lf 1153049061244076102) (lf 9887797112474035109892)) (node (lf 1564861) (lf 8264925065921484406828) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 9372081014206750490710) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 74772159791112) (lf 3178761) (lf 3178761))) (node (node (lf 2080563219) (lf 918839887569453084) (lf 2080563219) (lf 2080563219)) (node (lf 12027736542807803314182) (lf 1008905284255219758) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 85221681496078) (lf 6912794663) (lf 6912794663)) (node (lf 3391829) (lf 6124994650483552600078) (lf 3391829) (lf 3391829))) (node (node (lf 1351717) (lf 100067639017502) (lf 1351717) (lf 1351717)) (node (lf 53331750395977) (lf 963882482523619404) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 1130512369261789222) (lf 62129856946281) (lf 62129856946281)) (node (lf 963877533110681628) (lf 891795194289455126) (lf 963877533110681628) (lf 963877533110681628)))) (node (node (node (lf 11074183301) (lf 109964250497096) (lf 7248412720) (lf 11074183301)) (node (lf 131403384971407) (lf 117659959361622) (lf 131403384971407) (lf 131403384971407)) (node (lf 123159866671304) (lf 1135024766727454806) (lf 123159866671304) (lf 123159866671304)) (node (lf 14020088513050675347548) (lf 1130537662458789992) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 112711552966797) (lf 783718704608559132) (lf 135247849947216) (lf 112711552966797)) (node (lf 1548349) (lf 954863188104085548) (lf 1548349) (lf 1548349)) (node (lf 15101305049) (lf 1130522262853320712) (lf 15101305049) (lf 15101305049)) (node (lf 3522845) (lf 1153030365385375752) (lf 3522845) (lf 3522845))) (node (node (lf 963870386419851398) (lf 117658213859356) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 57729796874311) (lf 954868685796442158) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608430249) (lf 1130522263658627092) (lf 128108608430249) (lf 128108608430249)) (node (lf 3260771) (lf 140747018371086) (lf 3260771) (lf 3260771))) (node (node (lf 8412490009117514285188) (lf 1080963976731164702) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8929188018558074372242) (lf 1080981570393604182) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17181843694) (lf 10402529328) (lf 17181843694) (lf 17181843694)) (node (lf 94569275613228) (lf 82470620495894) (lf 94569275613228) (lf 94569275613228)))) (node (node (node (lf 13355786375) (lf 138551552901244) (lf 972886377069330500) (lf 13355786375)) (node (lf 12282405043) (lf 1080973873006903368) (lf 12282405043) (lf 12282405043)) (node (lf 2056403) (lf 131955086458956) (lf 2056403) (lf 2056403)) (node (lf 9445881521099734106334) (lf 630578719186059272) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 783713206178758790) (lf 7895981168451274506268) (lf 1108019656671527020) (lf 783713206178758790)) (node (lf 8523341871) (lf 9298059827641410191404) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 1130493675819008012) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 1153056753664835592) (lf 3457325) (lf 3457325))) (node (node (lf 1269907) (lf 105564391850014) (lf 1269907) (lf 1269907)) (node (lf 119310502125705) (lf 131953073193006) (lf 119310502125705) (lf 119310502125705)) (node (lf 1126030764498567338) (lf 1130522263792844822) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3482023) (lf 675621313334919188) (lf 3482023) (lf 3482023))) (node (node (lf 127005338427527) (lf 9371864810638310735902) (lf 127005338427527) (lf 127005338427527)) (node (lf 990910679573217428) (lf 138551351492732) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8389566549) (lf 138003205521476) (lf 8389566549) (lf 8389566549)) (node (lf 139651064332414) (lf 90165322743844) (lf 139651064332414) (lf 139651064332414))))) (node (node (node (node (lf 1204357) (lf 1144021519279570988) (lf 891803990382641190) (lf 1204357)) (node (lf 11611234443) (lf 105564660367404) (lf 11611234443) (lf 11611234443)) (node (lf 135804116066455) (lf 1135023666544738388) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421687) (lf 1130534361642156102) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5033287691) (lf 16107724912) (lf 17180753988) (lf 5033287691)) (node (lf 135802505322663) (lf 1144031964371599446) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980353237) (lf 139652339056726) (lf 16980353237) (lf 16980353237)) (node (lf 3162371) (lf 1153003977105915912) (lf 3162371) (lf 3162371))) (node (node (lf 117108525670547) (lf 1080962877085319196) (lf 117108525670547) (lf 117108525670547)) (node (lf 1663171) (lf 9298167914032467279916) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 140747891376140) (lf 16443547813) (lf 16443547813)) (node (lf 3293511) (lf 891789699281633292) (lf 3293511) (lf 3293511))) (node (node (lf 1581213) (lf 9371720695450234617886) (lf 1581213) (lf 1581213)) (node (lf 44535388872717) (lf 116561118920788) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735783) (lf 1130531060825522212) (lf 140203907735783) (lf 140203907735783)) (node (lf 92369916755996) (lf 140747421122580) (lf 92369916755996) (lf 92369916755996)))) (node (node (node (lf 4630585349) (lf 112163273736268) (lf 108856349327408) (lf 4630585349)) (node (lf 103365704237196) (lf 12886376616) (lf 103365704237196) (lf 103365704237196)) (node (lf 6510288981) (lf 14228652116) (lf 6510288981) (lf 6510288981)) (node (lf 7852597337) (lf 17181139024) (lf 7852597337) (lf 7852597337))) (node (node (lf 13758472331) (lf 6420178592157042720796) (lf 1044953867785797712) (lf 13758472331)) (node (lf 2056381) (lf 900818893063913516) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 1130484879457419272) (lf 14967038111) (lf 14967038111)) (node (lf 3326217) (lf 74772159954952) (lf 3326217) (lf 3326217))) (node (node (lf 5838659591) (lf 1080969474155085852) (lf 5838659591) (lf 5838659591)) (node (lf 118210990497927) (lf 105565331505198) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 1130538755930636302) (lf 15638257831) (lf 15638257831)) (node (lf 3359067) (lf 738668409583337486) (lf 3359067) (lf 3359067))) (node (node (lf 1315106069256880132) (lf 954862087652933662) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1513262256791060552) (lf 1144026467618766924) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 62129856913457) (lf 1130531060959739942) (lf 62129856913457) (lf 62129856913457)) (node (lf 92369916772382) (lf 140747555078166) (lf 92369916772382) (lf 92369916772382)))) (node (node (node (lf 1543577607) (lf 117660831891542) (lf 118754504278064) (lf 1543577607)) (node (lf 1071952929991475342) (lf 112163072311372) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 778315) (lf 1144046259633373296) (lf 778315) (lf 778315)) (node (lf 1153060609606975708) (lf 138004682096748) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 25840603750407) (lf 11275567132) (lf 140753863868496) (lf 25840603750407)) (node (lf 12953559221) (lf 1135007173199233068) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 1071941932593037320) (lf 843877) (lf 843877)) (node (lf 3490079) (lf 1071931485487497224) (lf 3490079) (lf 3490079))) (node (node (lf 188425) (lf 139648446742556) (lf 188425) (lf 188425)) (node (lf 57729259986953) (lf 1144019870146347054) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789159081) (lf 1071941933398343700) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211625) (lf 972855590743834638) (lf 3211625) (lf 3211625))) (node (node (lf 1324083581831888902) (lf 12886196254) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 48933972254741) (lf 1135030263480287328) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913395) (lf 138004279394352) (lf 7986913395) (lf 7986913395)) (node (lf 12886278307) (lf 9076770944255903072278) (lf 12886278307) (lf 12886278307)))) (node (node (node (lf 11208417415) (lf 13423370312) (lf 1098987168514752580) (lf 11208417415)) (node (lf 16308953267) (lf 954875282463555660) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956932425629850) (lf 8855392030659290234956) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9408965512754617893054) (lf 7305550239107557474312) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1155209) (lf 810743600907665436) (lf 1155209) (lf 1155209)) (node (lf 17114341567) (lf 8265060173910305767468) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 85221546950668) (lf 1925283) (lf 1925283)) (node (lf 3244337) (lf 7969669056758351577100) (lf 3244337) (lf 3244337))) (node (node (lf 10478164998020038606868) (lf 1008898686111711262) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 118760746303624) (lf 9371900848231422787630) (lf 118760746303624) (lf 118760746303624)) (node (lf 68727060930637) (lf 1130534358420930582) (lf 68727060930637) (lf 68727060930637)) (node (lf 3449251) (lf 738671708118220820) (lf 3449251) (lf 3449251))) (node (node (lf 8486285992611741450374) (lf 131951999451166) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1098999269854716052) (lf 1080973873946427464) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 139104664461525) (lf 16845209668) (lf 139104664461525) (lf 139104664461525)) (node (lf 98967590559788) (lf 7969885242734605287460) (lf 98967590559788) (lf 98967590559788))))) (node (node (node (node (lf 1204359) (lf 900827139535339566) (lf 891803991053746214) (lf 1204359)) (node (lf 15771984011) (lf 1008900885806055468) (lf 15771984011) (lf 15771984011)) (node (lf 9076770979996205891734) (lf 1135024766056366166) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310192311) (lf 140750777180230) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11476787339) (lf 1080980471888609364) (lf 1071965570347958342) (lf 11476787339)) (node (lf 1107989974220161174) (lf 1135039058768003184) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353181) (lf 138554572243056) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 1153011673687425032) (lf 3293443) (lf 3293443))) (node (node (lf 117110136348821) (lf 900819991501799452) (lf 117110136348821) (lf 117110136348821)) (node (lf 46734412128261) (lf 9372080991117006307372) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986815079) (lf 747682759824424974) (lf 7986815079) (lf 7986815079)) (node (lf 3490125) (lf 76973062357004) (lf 3490125) (lf 3490125))) (node (node (lf 303139) (lf 7527055295275178770462) (lf 303139) (lf 303139)) (node (lf 100344827885064449117683724) (lf 138551351476348) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203773452463) (lf 1130534359360454692) (lf 140203773452463) (lf 140203773452463)) (node (lf 98966986522652) (lf 1107966880113328148) (lf 98966986522652) (lf 98966986522652)))) (node (node (node (lf 2483200005) (lf 117659824472099) (lf 17180426288) (lf 2483200005)) (node (lf 26941189316623) (lf 116560313516116) (lf 26941189316623) (lf 26941189316623)) (node (lf 729161) (lf 16913006716) (lf 729161) (lf 729161)) (node (lf 1693418338862825560) (lf 1130534362850115672) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 11610988677) (lf 7526983236581629083676) (lf 1108004263508508752) (lf 11610988677)) (node (lf 2056383) (lf 963869287847215148) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 85221278351368) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244303) (lf 1098953083654275080) (lf 3244303) (lf 3244303))) (node (node (lf 100615985488007) (lf 9298059818845317169180) (lf 100615985488007) (lf 100615985488007)) (node (lf 8486466154191170060422) (lf 954863188238303278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 85222083657748) (lf 16577781959) (lf 16577781959)) (node (lf 3408225) (lf 1153012773601722382) (lf 3408225) (lf 3408225))) (node (node (lf 99517145063557) (lf 1135006072748081182) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728595) (lf 16107602032) (lf 1728595) (lf 1728595)) (node (lf 62129722499121) (lf 1130534359494672422) (lf 62129722499121) (lf 62129722499121)) (node (lf 107214598815774) (lf 82470620397590) (lf 107214598815774) (lf 107214598815774)))) (node (node (node (lf 2617368583) (lf 1572899) (lf 127550597431344) (lf 2617368583)) (node (lf 62125695688749) (lf 123158188589152) (lf 62125695688749) (lf 62125695688749)) (node (lf 1810635) (lf 8855355999663247949896) (lf 1810635) (lf 1810635)) (node (lf 1139548161054572732) (lf 17181139052) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1215997190170861574) (lf 1134999475544096796) (lf 1108004263508672600) (lf 1215997190170861574)) (node (lf 12685058221) (lf 954868685662224428) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 140754333794312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 8560262102494514708488) (lf 3309861) (lf 3309861))) (node (node (lf 5972860937) (lf 9298122869240100470812) (lf 5972860937) (lf 5972860937)) (node (lf 57730333745221) (lf 112161863598126) (lf 57730333745221) (lf 57730333745221)) (node (lf 1049465172316979368) (lf 140754333892628) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3195245) (lf 140747018469390) (lf 3195245) (lf 3195245))) (node (node (lf 10847144907794593103878) (lf 1135012669817847838) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102762974726248130400518164) (lf 1144052855897833596) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880275) (lf 138005084799024) (lf 16577880275) (lf 16577880275)) (node (lf 112163273637964) (lf 140747555569686) (lf 112163273637964) (lf 112163273637964)))) (node (node (node (lf 1122313) (lf 13691805772) (lf 7248412740) (lf 1122313)) (node (lf 134702322573461) (lf 1135019267558703180) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389402717) (lf 9371909871923351961676) (lf 8389402717) (lf 8389402717)) (node (lf 141304358904033) (lf 666607514862911496) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 5570207763) (lf 95667980976156) (lf 5570207763) (lf 5570207763)) (node (lf 12819226783) (lf 116559775957036) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 85221547048972) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 7969732107153134878732) (lf 3391803) (lf 3391803))) (node (node (lf 1302559) (lf 6420241643651337650206) (lf 1302559) (lf 1302559)) (node (lf 127557845983368) (lf 9371909855430677545006) (lf 127557845983368) (lf 127557845983368)) (node (lf 68726792429613) (lf 140754333909014) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391869) (lf 972858889278455828) (lf 3391869) (lf 3391869))) (node (node (lf 128104447402149) (lf 8855392005370522796062) (lf 128104447402149) (lf 128104447402149)) (node (lf 65426915254295) (lf 1008918478931624012) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041812513980628) (lf 138005219033156) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 900827139401121836) (lf 1044925280483409956) (lf 900827139401121836) (lf 900827139401121836))))) (node (node (node (node (lf 1335435) (lf 1008913530592428078) (lf 91266713518118) (lf 1335435)) (node (lf 59926672416805) (lf 98967724818478) (lf 59926672416805) (lf 59926672416805)) (node (lf 53332287348821) (lf 1144052856032051324) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050111280234678) (lf 127553751547984) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 42333143932939) (lf 1080987066810892384) (lf 8560262136579375169606) (lf 42333143932939)) (node (lf 516157) (lf 864786797509853228) (lf 516157) (lf 516157)) (node (lf 8523620447) (lf 8855401042256591503444) (lf 8523620447) (lf 8523620447)) (node (lf 3449251) (lf 7969741112153366380552) (lf 3449251) (lf 3449251))) (node (node (lf 954862087519248530) (lf 963870386285101084) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 97926681115941660810297348) (lf 918833291707645998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 1130512367651176462) (lf 7449927751) (lf 7449927751)) (node (lf 3342673) (lf 1153040261258608652) (lf 3342673) (lf 3342673))) (node (node (lf 1351843) (lf 8264925058224903012382) (lf 1351843) (lf 1351843)) (node (lf 13758972044) (lf 954873084245606472) (lf 13758972044) (lf 13758972044)) (node (lf 1144046262788374702) (lf 140754334023716) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 918841536836894748) (lf 747680004737122326) (lf 918841536836894748) (lf 918841536836894748)))) (node (node (node (lf 10000343173) (lf 131954483036272) (lf 1107994367903711280) (lf 10000343173)) (node (lf 61026049777679) (lf 109963377967176) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709622493385) (lf 1080980471687282772) (lf 123709622493385) (lf 123709622493385)) (node (lf 2089211) (lf 140754334449752) (lf 2089211) (lf 2089211))) (node (node (lf 13758734477) (lf 8264852999531353325596) (lf 1108013059601662032) (lf 13758734477)) (node (lf 1400987) (lf 1144013272942362668) (lf 1400987) (lf 1400987)) (node (lf 1585320401323098192) (lf 891797947497889800) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3391773) (lf 8560181037701221892104) (lf 3391773) (lf 3391773))) (node (node (lf 819742003734659206) (lf 8855355975473992138780) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 48933166964805) (lf 1135007173333450798) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161865) (lf 891797948303196180) (lf 7584161865) (lf 7584161865)) (node (lf 3514795) (lf 891790796243107854) (lf 3514795) (lf 3514795))) (node (node (lf 125906229502117) (lf 12215107614) (lf 125906229502117) (lf 125906229502117)) (node (lf 16309199059) (lf 1008922876843917396) (lf 16309199059) (lf 16309199059)) (node (lf 13577312604388730732592) (lf 10402431024) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 1008913529518686238) (lf 8560181045397803286550) (lf 1008913529518686238) (lf 1008913529518686238)))) (node (node (node (lf 4765048839) (lf 116561320345684) (lf 135247849947184) (lf 4765048839)) (node (lf 167133284016174) (lf 918844286421270600) (lf 167133284016174) (lf 167133284016174)) (node (lf 1827019) (lf 131954818023496) (lf 1827019) (lf 1827019)) (node (lf 14093884496544365527102) (lf 140754334629998) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11745222791) (lf 819749700650762268) (lf 1108013059601694824) (lf 11745222791)) (node (lf 16980091053) (lf 1144019870012129324) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 1130484879725854732) (lf 1876163) (lf 1876163)) (node (lf 3227943) (lf 1153040260990173192) (lf 3227943) (lf 3227943))) (node (node (lf 237595) (lf 9372080982320913285148) (lf 237595) (lf 237595)) (node (lf 48933703852041) (lf 9371864819434403758126) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449976939) (lf 85222218039318) (lf 7449976939) (lf 7449976939)) (node (lf 3211631) (lf 1153049057485979662) (lf 3211631) (lf 3211631))) (node (node (lf 100616656707719) (lf 7822338308443889827870) (lf 100616656707719) (lf 100616656707719)) (node (lf 134705007239381) (lf 116561118937172) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007157) (lf 138001997414468) (lf 2007157) (lf 2007157)) (node (lf 123158389915744) (lf 90165322580004) (lf 123158389915744) (lf 123158389915744)))) (node (node (node (lf 11342520455) (lf 1080976073842098252) (lf 17180524612) (lf 11342520455)) (node (lf 1098981675319574676) (lf 16107503728) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8389369933) (lf 9372026965513663807564) (lf 8389369933) (lf 8389369933)) (node (lf 141304224686273) (lf 7969660047360073564168) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 12013723795) (lf 9297942725255005323292) (lf 12013723795) (lf 12013723795)) (node (lf 17248559295) (lf 138550008840236) (lf 17248559295) (lf 17248559295)) (node (lf 7852630117) (lf 1044920335097200652) (lf 7852630117) (lf 7852630117)) (node (lf 3178821) (lf 972854491231944716) (lf 3178821) (lf 3178821))) (node (node (lf 10671546511) (lf 7379472335485979164702) (lf 10671546511) (lf 10671546511)) (node (lf 15772262603) (lf 112162401321036) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 90170355908644) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 972858889278619668) (lf 3506557) (lf 3506557))) (node (node (lf 127554691580068) (lf 9298122870339612098590) (lf 127554691580068) (lf 127554691580068)) (node (lf 103367511432038939215151126) (lf 14228570196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041811574325428) (lf 138001997496390) (lf 1135041811574325428) (lf 1135041811574325428)) (node (lf 13087637548) (lf 1107975676206120996) (lf 13087637548) (lf 13087637548)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080971124496269356) (lf 91264834207782) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 9372080983420424912926) (lf 3154485291) (lf 3154485291)) (node (lf 119311441649815) (lf 17047142526) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 108862053908550) (lf 7986798679) (lf 7986798679))) (node (node (lf 13490266249) (lf 14362894422) (lf 140751984590916) (lf 13490266249)) (node (lf 135801968418983) (lf 1135023665605214292) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980386013) (lf 123159664394326) (lf 16980386013) (lf 16980386013)) (node (lf 1157564759124213952) (lf 7969669054559328321544) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1946329093) (lf 12080873500) (lf 1946329093) (lf 1946329093)) (node (lf 614467) (lf 9298122878036193493036) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1130534357749841932) (lf 6778560549) (lf 6778560549)) (node (lf 3162439) (lf 140746884153356) (lf 3162439) (lf 3162439))) (node (node (lf 1581215) (lf 8264916051025648255006) (lf 1581215) (lf 1581215)) (node (lf 42336231399437) (lf 139650192015486) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503521126143666995246) (lf 137999715794980) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3506559) (lf 8560181044298291658772) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1089541) (lf 12886376611) (lf 1153040263003439142) (lf 1089541)) (node (lf 846771849111306380) (lf 1135002774884286510) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 729175) (lf 1080976073640771660) (lf 729175) (lf 729175)) (node (lf 974965) (lf 138004682096720) (lf 974965) (lf 974965))) (node (node (lf 9887797121270128132100) (lf 1144052856904466556) (lf 1107994367904022598) (lf 9887797121270128132100)) (node (lf 1548467) (lf 9297942734051098345516) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 9298240000213807661152) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 972852292208689160) (lf 3211529) (lf 3211529))) (node (node (lf 5838659603) (lf 12886179868) (lf 5838659603) (lf 5838659603)) (node (lf 98531217821732469624815622) (lf 1080962878293278766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 1071941932995690510) (lf 16040927463) (lf 16040927463)) (node (lf 3424597) (lf 675618012652552206) (lf 3424597) (lf 3424597))) (node (node (lf 1315075282931302404) (lf 105565197156382) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 62127843418185) (lf 1008918478797406284) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 91269867634726) (lf 62129856946257) (lf 62129856946257)) (node (lf 1080971123422527516) (lf 972859988790083606) (lf 1080971123422527516) (lf 1080971123422527516)))) (node (node (node (lf 738671712145571973) (lf 112162400469027) (lf 130849266335792) (lf 738671712145571973)) (node (lf 131403384938639) (lf 123157517500512) (lf 131403384938639) (lf 131403384938639)) (node (lf 778333) (lf 1144031965982212182) (lf 778333) (lf 778333)) (node (lf 14020088513050675216444) (lf 1130538761970434152) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7527046286980775231620) (lf 98967322066972) (lf 17180754000) (lf 7527046286980775231620)) (node (lf 4094009373) (lf 963870387358842924) (lf 4094009373) (lf 4094009373)) (node (lf 17248821469) (lf 1130531058946473992) (lf 17248821469) (lf 17248821469)) (node (lf 3359007) (lf 972852292208951304) (lf 3359007) (lf 3359007))) (node (node (lf 1543675913) (lf 123155772080156) (lf 1543675913) (lf 1543675913)) (node (lf 44535120453641) (lf 963875885051199534) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789388489) (lf 1130531059751780372) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309923) (lf 891790796914212878) (lf 3309923) (lf 3309923))) (node (node (lf 8412526037914533249156) (lf 1135007172259708958) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1744981) (lf 1135024765922148438) (lf 1744981) (lf 1744981)) (node (lf 140753663541480) (lf 16844980272) (lf 140753663541480) (lf 140753663541480)) (node (lf 107213927809068) (lf 140747555340310) (lf 107213927809068) (lf 107213927809068)))) (node (node (node (lf 10134610055) (lf 139651064529022) (lf 1044943972181000260) (lf 10134610055)) (node (lf 12148170899) (lf 1135017068535447624) (lf 12148170899) (lf 12148170899)) (node (lf 1728667) (lf 138552156323916) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106302) (lf 7305541231908302716936) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 9597722761) (lf 8264916049926136627228) (lf 9597722761) (lf 9597722761)) (node (lf 8523341855) (lf 9371846803936382615596) (lf 8523341855) (lf 8523341855)) (node (lf 1892515) (lf 747682759690207244) (lf 1892515) (lf 1892515)) (node (lf 3359023) (lf 1152999579327774732) (lf 3359023) (lf 3359023))) (node (node (lf 1269899) (lf 900812295054622750) (lf 1269899) (lf 1269899)) (node (lf 128106595147913) (lf 138550143057966) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930667) (lf 1130531059885998102) (lf 68727060930667) (lf 68727060930667)) (node (lf 3252619) (lf 7969669061156398088212) (lf 3252619) (lf 3252619))) (node (node (lf 127005875298439) (lf 116558836432926) (lf 127005875298439) (lf 127005875298439)) (node (lf 9003002018649834406036) (lf 139650863120510) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576213) (lf 127553751547972) (lf 139104664576213) (lf 139104664576213)) (node (lf 783720904101576748) (lf 972867685371641892) (lf 783720904101576748) (lf 783720904101576748))))) (node (node (node (node (lf 1335429) (lf 98967723819043) (lf 91264834371622) (lf 1335429)) (node (lf 15772000427) (lf 900814494748966956) (lf 15772000427) (lf 15772000427)) (node (lf 9076798002144061571270) (lf 1144030865799495764) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805995245751) (lf 1098987171132375110) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 9597722763) (lf 16913031292) (lf 972886377069412422) (lf 9597722763)) (node (lf 135801968320663) (lf 1080987067146436704) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832803997) (lf 131956428636256) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 7305649318299359805448) (lf 3187075) (lf 3187075))) (node (node (lf 117110136283283) (lf 1135006072613863452) (lf 117110136283283) (lf 117110136283283)) (node (lf 1728707) (lf 9371954890327439704108) (lf 1728707) (lf 1728707)) (node (lf 134155989721252) (lf 1130485979371716622) (lf 134155989721252) (lf 134155989721252)) (node (lf 3342663) (lf 1153030365653811212) (lf 3342663) (lf 3342663))) (node (node (lf 1843357) (lf 810743601041883166) (lf 1843357) (lf 1843357)) (node (lf 59928820162573) (lf 117660630548566) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192058031) (lf 90170356236324) (lf 132507192058031) (lf 132507192058031)) (node (lf 774708756574732316) (lf 9002983966861419020308) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 1409392645) (lf 1474595) (lf 5369266224) (lf 1409392645)) (node (lf 846771849111306380) (lf 109963243749448) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 729173) (lf 14362869846) (lf 729173) (lf 729173)) (node (lf 958569) (lf 17181925456) (lf 958569) (lf 958569))) (node (node (lf 95118293049483) (lf 810734804814512156) (lf 118754504278096) (lf 95118293049483)) (node (lf 1564851) (lf 918833291573428268) (lf 1564851) (lf 1564851)) (node (lf 17114587295) (lf 738675560167014408) (lf 17114587295) (lf 17114587295)) (node (lf 3178765) (lf 972852292208853000) (lf 3178765) (lf 3178765))) (node (node (lf 100615985488019) (lf 1135012669683630108) (lf 100615985488019) (lf 100615985488019)) (node (lf 1035945575462789314) (lf 900819992709759022) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577847527) (lf 140754333843470) (lf 16577847527) (lf 16577847527)) (node (lf 3391835) (lf 7969732108252646506510) (lf 3391835) (lf 3391835))) (node (node (lf 99517413531813) (lf 963869286907691038) (lf 99517413531813) (lf 99517413531813)) (node (lf 1513271052884082760) (lf 14228553812) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129856716849) (lf 91269867864102) (lf 62129856716849) (lf 62129856716849)) (node (lf 878296495940796446) (lf 891795194289618966) (lf 878296495940796446) (lf 878296495940796446)))) (node (node (node (lf 2617319431) (lf 138550680248444) (lf 1071975465952673840) (lf 2617319431)) (node (lf 1071961176664260750) (lf 1573032) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825608356753915930) (lf 1144052856703139964) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153060609606975676) (lf 138005084799084) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 9961448981879698046982) (lf 963862689703706652) (lf 140753998102608) (lf 9961448981879698046982)) (node (lf 12953559213) (lf 1144014372453990444) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 1130534357481406472) (lf 876645) (lf 876645)) (node (lf 3178789) (lf 1098953083654373384) (lf 3178789) (lf 3178789))) (node (node (lf 5972877321) (lf 9298113862040845713436) (lf 5972877321) (lf 5972877321)) (node (lf 48933703852101) (lf 109962840309806) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080992019110461640) (lf 1130534358286712852) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3309929) (lf 1044913185855504398) (lf 3309929) (lf 3309929))) (node (node (lf 1324114368627269666) (lf 954868684722700318) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 64327135043605) (lf 1144037462735044704) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679251) (lf 10402758704) (lf 7852679251) (lf 7852679251)) (node (lf 109962437656611) (lf 1153040261929697302) (lf 109962437656611) (lf 109962437656611)))) (node (node (node (lf 13355901063) (lf 1080973874818842696) (lf 140750776483908) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 963882481718313036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810525) (lf 9371900864724097204300) (lf 1810525) (lf 1810525)) (node (lf 141304359002353) (lf 7969633025762309292040) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 9530605704) (lf 819750800162406428) (lf 9530605704) (lf 9530605704)) (node (lf 12819292335) (lf 8855355984270085161004) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 137998105083916) (lf 1990851) (lf 1990851)) (node (lf 3277107) (lf 1153003977374351372) (lf 3277107) (lf 3277107))) (node (node (lf 10478164998020038606860) (lf 1080956280149770270) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 127556839325832) (lf 8265105211006091182126) (lf 127556839325832) (lf 127556839325832)) (node (lf 68727060930605) (lf 1130537656955863062) (lf 68727060930605) (lf 68727060930605)) (node (lf 3187075) (lf 747678906567671828) (lf 3187075) (lf 3187075))) (node (node (lf 8486322021408760414342) (lf 138549069316126) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1761367) (lf 1144024268729729096) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 130852286480452) (lf 139104664461493) (lf 139104664461493)) (node (lf 107214464712748) (lf 891802893421166628) (lf 107214464712748) (lf 107214464712748))))) (node (node (node (node (lf 1335431) (lf 918841538044854318) (lf 7969885243834116915238) (lf 1335431)) (node (lf 8633859947400709554314) (lf 1080958479844114476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9076798002144061472918) (lf 1144031965311123542) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805189939383) (lf 140754334302278) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 13624500363) (lf 1135023667417153620) (lf 1098987168514834502) (lf 13624500363)) (node (lf 1107986125593821334) (lf 1144046258022760560) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9298167940976408625308) (lf 139654083887216) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3326211) (lf 747672309497905160) (lf 3326211) (lf 3326211))) (node (node (lf 117110136283269) (lf 918834390011314204) (lf 117110136283269) (lf 117110136283269)) (node (lf 97926681115943860034904130) (lf 100067639148590) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274567) (lf 1130494775464869902) (lf 7047274567) (lf 7047274567)) (node (lf 3178833) (lf 140746884251660) (lf 3178833) (lf 3178833))) (node (node (lf 319523) (lf 95668115193886) (lf 319523) (lf 319523)) (node (lf 100344827939109294114897932) (lf 139650863104126) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1144046262788374758) (lf 1130537657895387172) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 100066498150428) (lf 140747421351956) (lf 100066498150428) (lf 100066498150428)))) (node (node (node (lf 4630683653) (lf 117660831875158) (lf 108857020432432) (lf 4630683653)) (node (lf 61026184060967) (lf 123157383282784) (lf 61026184060967) (lf 61026184060967)) (node (lf 123709622509781) (lf 17047224446) (lf 123709622509781) (lf 123709622509781)) (node (lf 1024123) (lf 1130537661385048152) (lf 1024123) (lf 1024123))) (node (node (lf 13758472325) (lf 86871887822876) (lf 140751984590928) (lf 13758472325)) (node (lf 1466539) (lf 1008905284121002028) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348696) (lf 137997836484616) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326223) (lf 140746615717896) (lf 3326223) (lf 3326223))) (node (node (lf 118208171532423) (lf 112160655638556) (lf 118208171532423) (lf 118208171532423)) (node (lf 1035945575395639430) (lf 963870387493060654) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 137998641790996) (lf 16577781927) (lf 16577781927)) (node (lf 3440993) (lf 78070694674446) (lf 3440993) (lf 3440993))) (node (node (lf 125906229469349) (lf 1144013272002838558) (lf 125906229469349) (lf 125906229469349)) (node (lf 5839167571) (lf 16912908412) (lf 5839167571) (lf 5839167571)) (node (lf 62129454063665) (lf 1130537658029604902) (lf 62129454063665) (lf 62129454063665)) (node (lf 918841536971112478) (lf 140747555242006) (lf 918841536971112478) (lf 918841536971112478)))) (node (node (node (lf 4764852231) (lf 1573027) (lf 1071984262045827120) (lf 4764852231)) (node (lf 167129056133164) (lf 131954281611376) (lf 167129056133164) (lf 167129056133164)) (node (lf 2056413) (lf 116561655005256) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 17181925484) (lf 2089087) (lf 2089087))) (node (node (lf 10671480971) (lf 1144006674798854172) (lf 1153052360986968152) (lf 10671480971)) (node (lf 12685058205) (lf 963875884916981804) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 698136016963354636) (lf 1892581) (lf 1892581)) (node (lf 3326245) (lf 972852293551194120) (lf 3326245) (lf 3326245))) (node (node (lf 729109) (lf 9371909845535072895004) (lf 729109) (lf 729109)) (node (lf 48933166948361) (lf 7896125293534955274286) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110232232) (lf 738675561106538518) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3244397) (lf 8560262105793049591822) (lf 3244397) (lf 3244397))) (node (node (lf 100617059377319) (lf 1144019869072605214) (lf 100617059377319) (lf 100617059377319)) (node (lf 134704738771155) (lf 109964049170504) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880243) (lf 138005219033136) (lf 16577880243) (lf 16577880243)) (node (lf 1597608) (lf 747687703466000420) (lf 1597608) (lf 1597608)))) (node (node (node (lf 4899020807) (lf 954875284275494988) (lf 130849266335812) (lf 4899020807)) (node (lf 134702322458773) (lf 1144026466813460556) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321693) (lf 8855446073854818779212) (lf 6510321693) (lf 6510321693)) (node (lf 141304358904001) (lf 666607516205088776) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 3422740499) (lf 7822203199355556839452) (lf 3422740499) (lf 3422740499)) (node (lf 17114325167) (lf 117659287601196) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 137998105182220) (lf 7315726437) (lf 7315726437)) (node (lf 3506491) (lf 1153011673955860492) (lf 3506491) (lf 3506491))) (node (node (lf 10551960965571011592206) (lf 810742501530239006) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7181279307) (lf 9372026949020989390894) (lf 7181279307) (lf 7181279307)) (node (lf 68726792233005) (lf 1130494776941264932) (lf 68726792233005) (lf 68726792233005)) (node (lf 3416479) (lf 140747420860436) (lf 3416479) (lf 3416479))) (node (node (lf 128104447402121) (lf 9298113863140357341214) (lf 128104447402121) (lf 128104447402121)) (node (lf 65426781003799) (lf 1080976072969683020) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135041812513980596) (lf 17181139012) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 918828892922937388) (lf 90167201890340) (lf 918828892922937388) (lf 918828892922937388))))) (node (node (node (node (lf 1597579) (lf 1080971124630487086) (lf 1071947978161913894) (lf 1597579)) (node (lf 59926672416781) (lf 100067236446254) (lf 59926672416781) (lf 59926672416781)) (node (lf 5973401685) (lf 13423345736) (lf 5973401685) (lf 5973401685)) (node (lf 1112522164304265398) (lf 138004279394384) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 24740957888517) (lf 1080987068958376032) (lf 972886378411655238) (lf 24740957888517)) (node (lf 1007677) (lf 95669054717996) (lf 1007677) (lf 1007677)) (node (lf 6510338079) (lf 9372081013107238862932) (lf 6510338079) (lf 6510338079)) (node (lf 3482023) (lf 1153012773199069192) (lf 3482023) (lf 3482023))) (node (node (lf 954862087049461892) (lf 1080963976596946972) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 97926681115943859833552900) (lf 12081020974) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 137998239399950) (lf 7449927719) (lf 7449927719)) (node (lf 3162451) (lf 1153049057351761932) (lf 3162451) (lf 3162451))) (node (node (lf 1368227) (lf 8855220868584682405918) (lf 1368227) (lf 1368227)) (node (lf 120960038027404) (lf 1144024268595511368) (lf 120960038027404) (lf 120960038027404)) (node (lf 1144046262788341934) (lf 137999849750566) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 10469531676) (lf 747680006079299606) (lf 10469531676) (lf 10469531676)))) (node (node (node (lf 11074084997) (lf 138550546030716) (lf 140750776483888) (lf 11074084997)) (node (lf 91277957943850287122169894) (lf 112162401222732) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123159866687700) (lf 1135023667215827028) (lf 123159866687700) (lf 123159866687700)) (node (lf 2056435) (lf 127553751580776) (lf 2056435) (lf 2056435))) (node (node (lf 95118293049477) (lf 8855148809891132719132) (lf 140753058463824) (lf 95118293049477)) (node (lf 2056363) (lf 105565331488812) (lf 2056363) (lf 2056363)) (node (lf 15101321433) (lf 1130512367248523272) (lf 15101321433) (lf 15101321433)) (node (lf 3440925) (lf 891787500258377736) (lf 3440925) (lf 3440925))) (node (node (lf 963857191810515078) (lf 9298077833243826683932) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 57729259987013) (lf 1144014372588208174) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 1130512368053829652) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162467) (lf 78070694838286) (lf 3162467) (lf 3162467))) (node (node (lf 125906229436549) (lf 954863187164561438) (lf 125906229436549) (lf 125906229436549)) (node (lf 14295916691) (lf 1080980470881976404) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363561) (lf 16844881968) (lf 141303419363561) (lf 141303419363561)) (node (lf 1080971123556745246) (lf 1153030366324899862) (lf 1080971123556745246) (lf 1080971123556745246)))) (node (node (node (lf 9597689991) (lf 117660629778467) (lf 17180753968) (lf 9597689991)) (node (lf 167133284016172) (lf 13423149128) (lf 167133284016172) (lf 167133284016172)) (node (lf 2056415) (lf 8265096218100487585864) (lf 2056415) (lf 2056415)) (node (lf 141304358953199) (lf 1130538762775740532) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11745353871) (lf 864785696924467228) (lf 140753058496616) (lf 11745353871)) (node (lf 16980091037) (lf 7527172396562072010796) (lf 16980091037) (lf 16980091037)) (node (lf 1876131) (lf 698140415009931276) (lf 1876131) (lf 1876131)) (node (lf 3309863) (lf 1153049057083326472) (lf 3309863) (lf 3309863))) (node (node (lf 253979) (lf 774711505488019486) (lf 253979) (lf 253979)) (node (lf 57729796874249) (lf 116559910174766) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 137998776172566) (lf 16040943819) (lf 16040943819)) (node (lf 3285391) (lf 1107963581578444814) (lf 3285391) (lf 3285391))) (node (node (lf 127005875314855) (lf 7896125284738862252062) (lf 127005875314855) (lf 127005875314855)) (node (lf 121510599237781) (lf 117660630564950) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389566579) (lf 10402529348) (lf 8389566579) (lf 8389566579)) (node (lf 131954482937968) (lf 972867685371478052) (lf 131954482937968) (lf 131954482937968)))) (node (node (node (lf 13490004103) (lf 1135019269370642508) (lf 1044953867785797700) (lf 13490004103)) (node (lf 1098977826827436180) (lf 16912810108) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241755165) (lf 9372081008709192351820) (lf 6241755165) (lf 6241755165)) (node (lf 141304224555201) (lf 666607518889443336) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 14161207443) (lf 9371729701549977747484) (lf 14161207443) (lf 14161207443)) (node (lf 17248559293) (lf 139649520484396) (lf 17248559293) (lf 17248559293)) (node (lf 7315693637) (lf 1130531059214909452) (lf 7315693637) (lf 7315693637)) (node (lf 3195205) (lf 140746883989516) (lf 3195205) (lf 3195205))) (node (node (lf 14966579351) (lf 7527046288075924013086) (lf 14966579351) (lf 14966579351)) (node (lf 13758980235) (lf 1491124) (lf 13758980235) (lf 13758980235)) (node (lf 69826572574767) (lf 137999715696676) (lf 69826572574767) (lf 69826572574767)) (node (lf 3539325) (lf 1044916484390289428) (lf 3539325) (lf 3539325))) (node (node (lf 1044928033423917192) (lf 9371909846634584522782) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119311441748119) (lf 14362787926) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 972886381565771846) (lf 2023543) (lf 2023543)) (node (lf 963864884028997667) (lf 140748494864420) (lf 963864884028997667) (lf 963864884028997667)))))))
set_option maxRecDepth 524288 in
private def p32900 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc6e7f28033060a3fdc1c8831b0e021d9c3588fdd043e029c045923b81d63cb28d0c1d104ba1b668d086d8a4730aa4124523187c248c2906d20d246f459c91252358aba15ea90dc36d0aad476e295830b23b5480626283df0889476e1b191daa3e30c148f3921322cf4804386428d861614a41b1916683e33fd40f891f124350a1e143828d0585486e7f5921b099a4672919c17d239548c67fd85031fc948be0cf81eea45b053c7f9522b8036031a90fc197009e487a914c303005a0c720f8cff523e207c2913c6bd0d9147f610982c2a34f469c37f51f1a3fa47c2912c197243f148c0e951fd8a560c2c1b1833283e33fdc7fa8feb23e2014490d807b0d5a1be4387830503e23ff4290832707de014490d807b0d4e1dc437f830523fa16161e3831d1fc907c6028921b00f61ab437c8761243e3f5c901852d033e0a3c20481f10c3a08cc32b8fdd1ffe197c7fc855d0b5214742c25223a43601ec910c6ab0e621b7c909521f8a4a065c02881d30db21dbc352921d80f6486e0168fe4a4333fe42df8ffea42f08d40e8521583ae1672909c1970a4a074a908c23301c9483e0b8804122f94836182852107e20c9a905c4c9088547f68fe843ea41347f42215207a24e1c22902c06f240705347cc52018e621b7a8ffc45d073147f62648ffea3f713a42cc51f989d216821ffc40307fe11b28fbd18d0e9547d611b81d0a3e70c0c28183cb063947c60ac8ff2a3df197c7ff44178c36164c2794415882a116c20b51ed80e2452a8f5c3bb082547a601580291de5479e29083f9064d479639886aaa3c7018404442998a6a019419a4297852e0abc14c51e18a1215528efc5f504d217e28eac19723a9033e0cb823503a2033c8eec6dd0d6b1d9c35a51db880e0cd28ecc00d001204f28ebc009027d475628c805903a50cbe185832e850701ac199427f85060a9c13f512580e244928e9c405065d051622b845105e619a20a0c145002a05020e0c19d008607022fec0f9023117e62fe84db0bf147463bd86e58eca1b928e7c5d10bed47361778290a39703e409f47518df21d428e4c5170a3240520d5c195006208840d551c781f2047a8e2c11504f9188631e863b0d0d187630e84e30c41470e82290470b4a410a3bac2a30eea1dca8e0c19f0a6e07c28dfc2eb228146f6297865f0c3546ee30d8619051e10428dcc3bd0bb546de0d0820d00494676028919ca36b005c27951b38a4a46c61828324a35f0c1402e8326a35b099416151ab833e14cc27951a98b3e1a92368c07b0da2469e3b886a68ddb1d9c37651a58a7e07448d1c59f0e9546863b786e8a33f463438b519d860a0c9403d87070ede1a928cdc35f068a32fa8ccc20b04911db62f28a348e4f1db4393519789e618fc2ea846ca32b149c2a847758f061bca34dc7750d361dae39a84b68d3b1a743b5519388ea19128c8c3030635463e01880391dd146363b78706a3171164235839aa31306540d551878a4e153a8c0c63f2301461618184f906a20c6a8c1d1310da546062e9846ca2ff17c4328517d81f2046a8bdc4af05f219aa8bcc48b073545de31e84ab0c2a19a22f3c5ed0bce13ca225c6390c0a19621cbc2c90aee19221cac39508960e5a329c2ed0cd50ff61fe872b0d9504862488652823b04740068120a2eb12e432e91738f021cca35cc76d0d7145c617b866ca2df142c0fa8552a2db13ec0d5516b85e6199a8b4c3e1087d459e2028334a2cb14242a8516384da0b0a8b0c265052542f68b090ad0c5642f28b0c6330c5242d28aac16122a9457e07c81428cdb18f4336515d8416089a3adc76f0eb5349e6948d2708d91c0e3988702a2b71dc436851598ba2187a8abc52b22a51b5e07c804504ee047a34cc6990dad02660b38098a2ab11b4156817286630c2c198515386160cca8a5c30b229545460d880248d8f127c57c411382261b1a8a7c57d049d1a8e35186c68c8b18dc322514d8c7a07c429985370cd9452e29c8332a29314dc0f75147833e07c28a2c0fd0279450e07c813c82271e0c399410d8226043401251418416093a89fc48b07c944f61858336a277448425c5139861614e419b5137833e14e40f8513587760faa899c70122631d9c35847578ece1d5a897c5d10be944b6242839aa257121c16c91298c76194a893c7710dfd449629c81ee800b001400084ff0af60c6c3ab87670e011ca63c18728a2471af439a46a38d461ccc25c5121a1de1cd2395c69d0e55447e24883a0a23b0b3c88346678c7a199a88dc6ff0ee21d3288cc20b0495445e294854e98c3135c30d4559885e31822abc55709ae156288ac4e309d2165a889c4d709b2165a888c4bd0ef9443e04d91068ec7045c1f6469f8d3e1d8a87dc2c721f544363c08772a2170a6c15b8252a21306840d182c2a20f082c11651058552092a881c63b05ba1952879c63721e51af63bb86bca20306bc16a8226a1ff0c34187846c883f107c1db83d2a1fb0edc1fe50fb890215bc32450f984ca43de10582d5058543d60ae848102d943ce24086468e7f1b3c2cfc76f0db116762ce84e10b3d1a3e347873f09a91b9e3c186e6a1e303e401243e787760f9a877c7770ee943b63c186c6a1d71e1c366c73d0d991e063c18780a1d3026c11646c385aa08a2350c4d50e961dbc39f44bd8d421b0a25dc37d0731111e25e84470975439e2b282bd08d9) (ReplayFast.packedGroup 6 0x5840b941c9833a07220e3c19d038d070e0ce81c2838b06740e241e9833e07a22b2c6410ac9194631d86508c9f18ec327464d8c76193219ac30b066909be0d1826e878b0c3c1e2418182c6060232ac63b0ca93fae16590f29faf01b48a443338a6a0cca7ccc2f322ed3cb631e917a864b01c489b42318922440a0f8c2b705620a4a049c0931fd607c402b8f2c819f091c2ce4093812608c40678ff306ca0c927b6c5a30b2d3cb68ee8f2c864b101c90440cf8c66033a118c0931f323db4031823101d63cb4029914b03e108c67cc81511fe6024c19c8365064a016c7f5422b84560aa41184f6d9f323f5c02c8ff70672024c7eb805903e20194067853b02923db40fe924a9fef0c948f78ff29fbb01948a94325812607c406791e905323ff428a8fe51ff20c947eb91a51fb93f961b2870980ca1c1e2989152864b0d94032914a85330d941858405053107c60678feb1fca07c40678feb0a2e1c1c7eb832524251c1e06786330e123fca0f8cf9903e23f747f580cf0e0e3f9619f8fe48e0f033c7f585170c663fcc38391f723d2033c7fa8ff68e0f1c1c7f550f985de43e28fac0f923e91b8637c86e08e0f033c28b8305064e0fbc38347098c523ff429b8409051e1c228fac28f028547a606784f91fc947760758092943b14bc50e51a5832e08dc2d691a4a3b7468c29f4325860a1b8437c870f064945260cf828f2291474e8fb853ea2730fe45f54fff86ea454a7fdc53523a51c963bb8724866f0c1419b4e91a30211b407f83c49b0f47ec30c409381263f726c2c197047a074218ec3030639074e0cb81d2943b197c30c4709819e18bc30f85d11ff50ffe0b88118866f0fcc19340939d220564049417d832e47d2049c0931fe63a44384809306160ffc748814d02a63e647b6806f01f2472c0a182f102fa0cdc79685350a7214c41498fd704a2099411a8a1c8ee3146490b4709880e480a383c0cf0c5e3fec7ff83e1099210fa2c2c06b2279100e27c85130b5a14fa049cff301263f5c7488feb00a2033c1a68517060a05347cc840308120fbc7fe9237064d100e067853b06de4822049c19f1fd63a4402880cf069a145c182840307de0c9c383876f029a054c3528f991eda01b40498439241e47a403d44039fd6033c748834d07fe14ec1b780cf0a7618bc3148ffb1ffa3ffc2e885370c32197c7fc85ad0b8629921ffc0cf0a76080a049c0f9080601446c38d8524020ffc87f8585004e47a404980248d571cc4355807a8dff01c489c4585819e145c182834d24120fbc19387090ee21bfc2c292468ea31ab43a8853ea2eb1d443564ff58b6614fa3aec06f23b50f661ec846c8e8314ac18591dc86670c2c037840d066907562c384d50eba1dc43a040cf83aa3fd429580cf06720c2c8ba80650665477619c8332a2eb3a440ea920503aa033c19c91571fe9156e24e917483ab3fac0ea91dd1d22018c7eb852500c23e6402483051fea484c37086f90e1e156c294921ca3df05447cc455b9fba3f940ea91dd1d22018c7eb80611f323fac292805f1e5a0124182823524261b8437c870f0ec247bc2ad921ca3df033c19c8ff50aae3fdc91892188ab707540248feb23ba3a440318fd724261b8437c876100be3cb411a85251fea156c2a48ff724623fe48f79112a46315742d485868ab707548ee8e9100923fac0318fd724261b8437c87610db61dc43a0805f1e5a08d42928197002e006418280cf06723fd42a7855b0b9617447fd850309aa3ffc2df92308ab7168c279855b0b0e48623aac7710ea947768ee8feaa4a307dc044524f843e13fc1c892348db31b6412c524d81ca08cc12c51a1832e46820eac1d51fd5492e01e8088a493161c916c6e10df21d820f7c17d027d07560f791dd1d223f5c7ee852503a948767fe83f90651477690e80ce83df3fd48ee81ef1ffa48b428486271ff547767cc8ff5019e0ce40a68e9103ee4774044522d9fea14b40678339245a1552923cfff09921112379c7830de60a8a0f7cff50a5a067c067828f03de48b60fb8e91243b0d047f2431b86720222067cff5019e0c6c0358f2d00ca3a440378f9900e23f5c0248019245a3f741b1852b243a1aac39886df242e148c8e98ffc8637033c18d8ff4a4633fe42ae8ff6a42f065c90b52238ba21862358d24124890c6e91180611f320c6c031806106d201f4358520d87e64832911ce911fd60124901806d24463f5a2c2d2310b09491628e91b0a47713a42cd520d860a149491d51dd807a07c60a48f6c819f07c47488ff5019e4496185852b06ce0cca779c19f224907560cb80ed01d63bcc796808b046a01540ea83eda3ba03421f4c3e908a60fb2348c05d24190c6e0a88ff2819f07c47488ff51fd6033c18d83691fe605447cc80ed1de603ac7ee8f2d0d22067c29681ef051e18ac7fe431b811200f401d8f6d1de605247cc80eb1fba3cb418d86918d223f5a18dc52d063613d42aa40cf83ee3f5c0678fdca477484c8b38326819f033c7cc80ed24763bca067c52500ba0c1490986e101da03ac37c8ef31e5a1c3c04580cf02560c9a921d1b12483034435a870aa47f13642cd523d88c61174207523ba4761a46292805d032e0c1411a808b03a2033c36d86e102ea1dc437c86910e1e0c9c1f791cb027e3db4078802f000d1ac67eb80eb1fba3cb411a8a3d1442473417782b70491)) (q (ReplayFast.packedGroup 6 0x7b28e9c31b1dc21dde1a390c48e2f16dc1a2853e8d5f1a3435780a686371c5c0768f21218a0c6c3bb836921160e741c68a5d0676429c032875d24963f4c0a48f948e2f1ddc0fb902924e61c5c82e805523ea022c936516da3a646c23bbd0dd0eee43127f2c05523ed1dde82e908b0e2e0d442db83df24d91c5e18d871721ba144c28b90e31fca429a38bd0c506360da438b90290a4a147c853870921c51c5e18d83690a2213347298e5100c607dc93d908b2496478480280391f2a09fc8728717079e28bc36a8a3506761c0c853831f0eee0e9421b8a36a26700c410d91888e2f00dc0d643a386d200fc0fc91e2866f01640e9431b9ca6394486a9133200a00fc19b80650e2e49bc86e831b20523bcc8b6853903da43e41d181c4a2db49bc86e87172266401401f90d5038e0e8e286862d21c90c6e19b927d24de437418d916d07454a0626b9152a4fb0cdc03287172266401493cc03f011149d616a9106a4df449419b51f3817a0e7218dc33700ca1c5c8999005007e0c6a38bd133200a07e49374337a266401486a90a724f243741a480ed066e07cc814927321ce417219bc7172266401401f8f21066e071c16a927c866f4354853927921ba0d2428b92752266401401f850d2116439401991f30dfa463419b91e31fa549f638b910721aa429c93c90dd069249d48999005007e417493f902924fa49ca93fc063011149f611a8a20a4f3429c86a92790686431293cd273226640140fc850b24ea429c0769278a4f707e401f806324d149e682e8f210116490487185270aa91c5e8539133200a00fc86a905d01d603b47af90c51e42015c1a1871721ba07e493bc50b03891c5e2db8717211549d6853808700fe0ce48999005007e41747298e5106d649a481490e724e703ac7af526fa4de4372938d15b0e9a14fa937c63321a944ce84580390a0e435482e80eb01da3d7c8628f21069e086c1c6808b226549b60768f20a4d71c1434c81aca2db0ce41b3908b21ba45b486251f18a4e47c2934c52d0a16499e91781ed038e43e40e2512580ca4492932c06522ad498e14b8a44a2db14640738f2107be16dc82e43a3a18a422c7af83a320b9453601c81ac874714648a6439d873a11541d14fe38cbe3f8a387c52500ba08dc3874e91848e3a421efd16d21f50f661ef83d8866f016c19b52618a6e0a3c8ac525f8e6612da8bbc2e906011c5e019838d0e2d1c6625b86f50e691c5e1d787190e2e449c8c69176899f133c92c524180ae43cc11c9240a4bb099413c525b8a6e07b206ac21309e5034e06a800301a5496611c8586a4af1584048c091042d3fd62978ff4a4ab13fc0458033043e44ce05391332321494e2588192a49f0f8c08f5247a22646528c2c38b2309491617982c2a46f121c326523180c2472a90ec5312279486624183e4a1cf0154873514d8ee216dc8a6521382e20472906c485073148260878100a1f700cc87d52058ba22872901c5030639480688d8316a3f7074c8b38326a3ef022c8fa4007800e03428fac23507d947c62df854ea3df14a49114c53879e314a003c6b5000d47a69038326a3cf122c8eec3e52377118c1cd51b98e361c028d9c06506614696032876ea34712bc0c0518f86fe02628c3cd811b0611b2885c2ef221545fe34a86dea2f70e348c85177a32213348d8516f8b3e3ff28b6d11b229145368d19148a297452427c80370e9a449c18e477180aa1dc28a4c4f90a7d0ec628b85b72362467c1d851379fee440e8b38ffca1f70e348c2470f8e1e3fda054c0a90049439e7fb8525046a1c3a7fad1150c313f9e88991869fc7445450e470f8e1e1b8637081d09d2314cc0f64d879b0e3fb419d8fe69b0f0d3c1a18fe287db0fb40e847838aba49223bbc53906691dbe29583348ecf43fc74844178a5e105a3b2c53723751d8e28c91a48ebf13dc7fa47498a5e361a3a3c05d24191d160cf914c8e871904873473d80da47d239dc5a9249d1cc602e91f08e5f0c148f3472d832a45b21cbc637072d1c8e31d917e88971284225472189161d8a0b6c15d02d905ee0af817a835306540d441a7832a069a0d6c195035905be0ae816e82d705740b5431786060c5a18cc30306310c7e181831e82f3057c0bc417782be05da0e6c19703990c9e182832683a3065c0e841cf832e073a32dc6390cb5196631c86588df718dc87d46478c6e191a191c30506450ca618283288c9318dc324465d8c721972362c6fb0d891c5639e873a8df31cf438a42638df2098a34bc6f90d2d1ade37c86b68d5b1be435646958e621a52386c7310e191ace39886b28e271d9438946f58eee1bd2371c7770dc5113e3c1844e8d271d7c349437b8ece0dea104c76704111c6e3b3871a8ddf1dbc377468d8ede1a3226ac74909a91c7e3a384d48e231d1426a46f78e861352227c72d089d1bd6397844e87731c8c1dc46f18e420ee2377c71f07710dee388837a85471bdc15146e38dea0a8a131c6f104c51a4e377826284131b8c10440078d26001a346c68d000d1a5634a80068d2f1a5c00350f380ae49127fec05d24250a0e18582829ff318fc8dc41ab8a0206aa7fbc05d236500d601a918e824318ec09046538c7a194a7f9c52d22dd04060b281008bb718fc2ed42178342085a332c63d0cc919a631e86688cd718f433541ed833e07b20f5c19f03d50e0e186838282e7) (ReplayFast.packedGroup 6 0xc741e381530236336a3f4cd051a0213dc15582bd045a33a40b282b302ce339c12582370fce0874671819d004a33b41858cf100ba0cfc3b147e782ca059c3f487e700494c3610e8ce2a61700fc0228ca902a6336a984c12b02ed1c8e24682d90e454c1e0ec81db22794c16051816ea607163c8a95301861e0c2c20852ff8c82157c23652fd8342067c12452fb826204dc01252f9882a10641dd8444a5ef0eec21c83e4a5eb084412752f3861a0e62978c5e90bde13ca977c49b093a311a976c4e309ae17ea975c37506da14ac89e52e9a24612da060c0c102e54b9e231845d08254b960bd92e3822612da970c49d093e275a96fd0731d920d0484852dd83ae093295fc495257d4a6615482a503b24a62128c4ab0cd1093612882b104990e5e2399207072d4b6e0eb8296a5b3164496852d785de075c96ac1f104954b4e28581c8a5a30bdc33541eb8a6e07aa967c3c302014b361699128a59715fc964c2e7094a1972963c4ab0ca549ae081926aa58b11f4324514f8192453a961c1d704954b0615482a5054e075c125865f05250896103825504494afe16f9128a57b11f41cb52bb82060f4293dc1e123991286250927a96d71dfc5b552b9835e099c13c529785ba4a5a959c0b525654ade0d78278a56b15fc32e52b381560092957c1af03f54aae132827ca54b11741cf46f98bfe048c14b43938df20e4a94bc487252d4a8e29981eaa543164417b824b00d2093a94ec7810cb94a6e0f0929981ba092294bc67b225149ee302865aa4e706bc114526d835e09ea935c5dd04f948ce0348024a40f1df438a84b2a40702f411651d18ade1bec8e88222a3a70b9c32d91a5a1d605ea8a6c52f0c31025e11680970ac60e0a86ec2b70451429e23c85e50c8d2dae2f28fea96a72dac1888b52a1170f5c23650298a6a3f7237cc6f90ef940161c1846c8ab310d42ac4fd3824617fc14a4f959312028c45f4f2183ae09220e1c50b03853b8603783309ca7141c89944cf8a1600fc0e2431b86ce46920f7c31b0d4e456c8a681ee8637474c93d920283df40142678e531e423d7c8538f9503de07d4814852524f63f4c18d8ee121160d0493590dd0d4943c603390f0a0bb14940e84f219e424172901cfd324d53c8618d8ee11fa60ce4845802d240640142839221240e3c82910c6d12265480e8459203214e0c6c770802d1f2a07bc19c8fd303ea49ac9109028a1bb167c0e94fd39f2a0c6c770804d00a23f4c93990a69f2b0c6c7708f9500a243727cacf9521bb480c8534f9586363b84950831b1dc243741a6851724d61a942cf918d064e0fbc729831b1dc24a5c9368fd302a648cc7ca52979ca601a47fe9028a407394c0359203099d4a1629385bf0aa1481e0748e52a3a7394c26783391ebe474c8534f5f80d61c1a0f7c4cf06363b847af81ef06721c1c94c41ef9ebe133c0f790a7240714c489e92af254907be18d8ee103de4a128fdc3cf240507be2678f5f1ca63a4481492a301f2149418d8ee1009e394c0f790c587de47ea355c6ab0dbd3d7e729806725453a460348e909ca74a5c18d8ee11ebe012c845802d00f61a9c89392072546394c266831d23220f1c9078f21071a4312729d29706363b847af804b211600b403d86a50b3e394c814921720b94a5e94b86a50b3e0c6c7708e5320523d7c025905d046a073294bd08b06363b841ac90dd005a3d7c025929aa477138c91d520786364a1477050e5808607127fbd2071fed4356203913c9ca70c6c770929706363b8482e8e53200a00ac94e90dd1ebe012c94d86a722b64a44872815902a643547ca83e12116483c28391331e41453684585072299394e18d8ee1253a43747298e5103ea4a8c955926ea56301142868277038d4a7618d84cf0a664a7485380710a7644f48a98375255f101c951529da116145c18d8ee1069a4a72956c4fb22654aae0229284a5531bb412c52a78ac2085a951d26d1fa549c627484d90bf5438e27d85130b5a49c489947778052012c03d44cfa546133c79090e30eee437428990c50b560f7c84552a5a1aa0c6c0ac8ee08ea300a428985ab0ea201ea951c77721ba0c6c9518ee0899f1ddc86e831b1dc2133c951c35f218949ae18d807b1dc11d6e90783c724d60c72267d27b06363b840748f5f009601ec0748f5f21c61ddc86e85130d4a47943ad874f20ba16b4267853ea4f70c6c9508ee0a2db144c2d5916c8eef0c6c770927b214e1ddc84590e324f6429c28e831b1dc24a76016919ca4f70c6c770927b009a49cc7e9527ba4f6431418d8ee125464a8494e52a386363b841a9908aa53b4174871929d218a01ac18d8ee100f61a9c35291270b3e05f481492a525463c82952d2a5008a40148bd908aa54b394c728908b22f64014934c1f524d105f628f817ca54703a494ecf5f06363b8494e92a1805a422a94fc5090a9d4a7618d8ee10096417494d90e304721aa437690c504bb16bc12e529b86363b8403d8159029a43547e9875d25331ddc8535297829a3f4a94ac06f22ad4a4e2839190a52314140d6517b8a0e45ea947c51d00524672946c37d0ac94a2e1328294a5130c74943c7050d5a01ea942c1531f294a0e0359156a4f749ec7ca51a980f646a40e8527d8a3a467293dc31b1dc2051c0aa8fd30eba4352939c31b1dc21d740ac90d4a4df01b4934526d8636053477051f78a72))) (q (q (ReplayFast.packedGroup 6 0xc91083390a1201d40778f5f23e238b41a38e148e5b087c35682ab057a08b423584590e5a1d0c3f38045036a0e8455783910f8d1f9e03a81fa8eb34a1c8c84743843e001415582bd045a1d0c6cd85bf142e16d40494743800a0aac15e822d08d6116428583a1043e284494283911bed1cb600286a902ce058c12380e48d5301d4077428d8722495212fc7590e064642002c2bd04be08cc35682ab045a0014013828d0b521aa4654803f19da36cc67184ff04b246248ad86ea8d5316a410f82590dd61d548ad873b035632e401f8d7c851b11ac22c8d05199a087c1d088151bdd001612f82330d5a009c0028db3051a14048c486d30dda09642d485b51c49001615e82b304be092c12786ad055608b42358459074201141198027000a1f9c2d486a90e5a087c12c86eb0eaa1cec3e3472d99da0d043a146a98b5201ec35386a9224e1bb412c821f0b9733b427f9311232100162e5804d00a205940b187f7000a04fc39681531a791cb60268005080e054c0ac8d42800b16a42ae8cdf1aba087c1c880048b97014419c87430e5a172c70547438672172c678472d8b52087c12c86eb0eaa1cec6ed85cb8a720a0a146cdb319c6364c2d482590dd61d5439d8d7c84bf1cb440b825f195e0aac15e822d0d5a1fa42d48db302ce058c2e582030e861aa43768ae90519282624f92e48e87009c235846108b2119c3a1807b00a201340ac91871aae1d746c4474382b205346c48d570eba35f41a08d808b97059c0b18a0904720a360728d1084bf0a3415582bd045a1ab439687e91b6616a40d586d30dda097a146c81705560af411686ad0e5a1fa46d9845908c211ac2338743004e338c654850123121b3c2cf8cd7051a339c027817c851b15742d48ce30a02009c8c4915b0e9a1b3c0ca800f00220aac15c8d1519fa14b46768303051a1a3c2e584f30a12152413d8ab8851b146c28e8d0b19e20a3498a4d158a2614fc1ac8cec99af0aac15e822d02ce058c66b8a08902f0aac15e822d0d5a1cb43f48db3102e338c28085a90aba009c68a9188902f116423586ad07420aac15e822d0e5a1fa42d4855d1b66205c28081ab1a2b1b4c3ab93110af52ba611c8258902f35f440ac391010628423f4cdb31b26140468281ab0daa1c0c3f447f782a635323f4cd05004e11ac0b08459074237bc1c888e123220c7c3f48ccd007a04246a647e986a63892396c6ad05560af4116846b08b20e8439687e79bde34141c8821f142206d455747518a5a07b2396c45908d60e84356803f05560af4116872d2616087c3a8839115d11d4610f8cb90fce36840f685390a5a376c6f38051069a13dc3a88dde8fcf08dc504472d808a00fc0da930b0e5a32e43e3c1531a711d3e20282948e5b087c1c88aae8d5b0aac15e822d08d60594159845902ce1d3c396819d034a3954356802507420c2c3e387e7043e4c3c6828ced19e2339c3f4824b0b5208dc67e881f03f21534654834110291f9e185845908d60e8415e8161056634047258deb1c0e1f9c1258daf046e205c05187928fcf147401981f303ea332471f834100a201ec2d6917522911f1e15582bd045a116423583a10fee1f9c68087c71bd51f9e15582bd045a1164235816702ca1cb41d0819d004a1ab40d2874f05664c3c12587e68e5b1d3c15582bd045a059415981671b8a462c6d987f71a2a092c0cf8025262236cc0b087911a02363c050872c9a2b36cc3f3c7e702ce058c072816502ce34540cf87fd0049335e11c80e519ad36ce6d9930d1a0136ce10d821f1b1d345668a8239046a36ca68ac46b08c211642338d151a4f08dc6934dcb82ce058c0724dc585560af4116846b08b2373c6e28ce88e9f0aac15e822d08d611643a78dcf19d21ab46e2c3a11af208843fb838f1b891ab66748dcf05560af4116846b02ca11640b3819d1caa00941d08dbd06160e4427f80331b82372c4349191010e1c1465a86ad2631372e19f83411b9607e465a4e5582ca059c908474f8e9e0aac15e822d08d6059422c81671caa087410f8ce3033a00941d08ced0616137467881c5262233d42da833b10fa21a498dc0870a9a0dba98bc16702c6039411991a8a42307140ce84dd0049395615582bd045a1d3c22c846b07424c443fbc16502ce1fdc3fc80248e9f05940b3874f004a37ac15582bd045a06746c78d01043611ac22c83a10fee1f1e1c68e208e9f0aac15e822d0f8e36bc680816702c60c2c6f58e070066149402e874f1b1e086c28391891caa1b3a3a7cdaf0616381c02e85251bd600cc26e816702c607143a78e3f03f233241a0807b0d4a39562cf921703a24844692474f9b5e0c2c703805d0a4a37ac19f84f90e9e1c348d8474f8a4a1d3c38b8e209ca314ec10047c782ca059c0cf8533004a0c2c26e84eb262e34046f58e0700661f1c6c781c503e607d46648e3f06b2014428b84f900f647943a7853f0b4618a42cb8e550cbe39423e3cdeb0066086c396c72d1c7e37ac283821b00660c2c70387c703ee33241a093128e5b0c2c7038deb067e1cb43fa87c70daa021c8f28cc92633014403d531788b211ac1d0930f08b211ac1d0821d0ff24c469888ced071633d298ac15919f14c4e0289220a61f1374185930f043e1fe4988c391071e377a987c16502c233b46788ce309fe07140f981f5195233f401683590b66145c29f874d224e) (ReplayFast.packedGroup 6 0x48c2094dfb88e60ea425c4def88fe4c126f5c2e70cb5379e16584810d7a43bc0b6926b1fd511e623c8109059605b26f1c1d72399373e25482f30cd1372e24284ca9b8b19dc3294cfb893611dc25b4cf999f633e423643fd87fa05e26e0c4a3025605e26ded105060136ce24f86390972156c399857d21da46fc064817a9b5f12dc6d3d1730cb5368620e90fc9b370bbc7904d93895e0be43344d8f856e0a9c9394d898496093c04792329b030b5486e827a9afb0b540d790dd24d935e6240816e9ad301a48e04d5d85f2468a6abc517005a13e4217842723d20c726a6c5290aa93526030915e98c710d4219842718c533260b281671991350e202861c9a7b01748b64d39a3b6074269acd351bfe37ec1a78dda9a6b34d46f183431bbd34d619e833b1c3132a66548dfb067e377a692c0ed03f5345601c85072311344614d8b329a1700648da4d018a424672671c0e9000533260ce804300492d3e27d81ac95d344ec3244815902a387240bc23d1665205640b8e0289db05940b384eb09da00923fbc0ed00051b46297859a8d530ce403d46a79c421fdc6c78deb08b211ac1cc8ce31a4a1aa4680816102ce2054664835300961b4410c80c700821a9a40ac2bd055605840b3803b0452031a368c50700721b448c447f78d5234040b28167033a010c3fb8daf15d22d3c0128deb0616381c02e8525102a039c664802d262d20563548d0102ce010c0b28b4f1b9e067401287f71b5e0af41598d25049220525a7cb4f1ad234446e74b4f9a162ba43fb8daf0246338c6928b4f1b9d34466858e0715d21fdc6d7806721ce34925a7c2bd0566032411a8073049201fc5a74d0b80de01946854ae995d234446644ae995d2019469a4ae98d523404021819d02ca059c69c80248fef2ba468a8cc900c61fdc69cc30b1a6b37ac19d8e069a2b2ba4688c3531bd52ba6574806300da342e6b4814d19912ba63548d01008606740b28167004a0c2c4368ae903e607d41b74ae982ce05940ce86a91a02010c5744ce38d5203a468046a99a1633243548d250136000c0338ce29a171aa4692809b1a151fde0b281670fed1aa63548daf019211ac22c809b073e0af41558161056608b46e78249046a23d45aa80a3153d1aa63548cc90136018c00146a98192026c35443ed847a147c1f64d0d894a05ea685c05f000534168dc919099fb011472a4cf589ee14fa678c06901c933b624082cb0c9133a603891f687630d141d84ce7868e4a3a671c14d1ad1337e2d486d9846e1b640be4cdb88320fe459b4cd7870e113a666c34b0e8d32d62d6886e995f01548fa4ca9868a0d446ed4ae98fae009256fd2ad142f4aa436948178676379a40ac23510351fde0ce803f00491fa607582488633469c18c47e783f6155a3e3d183014d1dde0fa85508e87022c920474180ae490a396c051064d1b1e0b281610d5b011408d45cb8376089a013d0fb0e021c6c1c68351075d000e0018dbd000633a46e786ad004e08842e58d78804f000c35680270b9700fc0228cb502a634d2013c45908d60e840018ce91b9e0e4427f86ad004e0aac15e822d0b9632d46bc839109fe06ac50886d504061c0c8c883390682455c6e045cb9af2009c01e8d3502c2462436a87030b960c7a001c6ad05560af4116846b08b2000c68083a11bd61d04664803f1b661b1c0428e071c420e3419d8ade8d8f000c3568741199200fc6c78deb1a02009c363872d1c7e0d44710472d80061ab43a08cc9007e363c6f58d01004e1cb2363ce530daa1c0c363474180061ab46f580271a021d046c780450d4d1d0672986d523ca1d0471f872d1c0e01441a0807a8e83394c36a91e506b21ddc03d90e31a4a013c7258dcb048e36ba396ce530daa1c0c3a086c7a2f63882353c1531a91172e08488e0800b022c053400385560af411686ad000a000c353802708d611642e5839f198203bc65c821f071e058c2da816709fe1b1c19c91910e021bb492646c795be3d7c19d8cbc8b971a9c23584590742087c988803d007e0aac15c85ca8d4f11ac1558459057232a401f803d074236cc98885cb84f22aba001c0050d5a000c2e58cf10d8e33f435385b30a62009c0228cdb19da0d6427b8cf5230a449c3a6853f02aa145489e8cf9080a342a363c0050006172c67885310d5a11ac22c839f19ea16d4353804519da4c4466d9153227a0d8c97b8cf9079a34342df8c6c8d4f000c67a85b500ea1ab40138db319c61404363872c8b97000c35685cb068e33d22e5c02700a201ec3539127004e172a396cdb32312338a001d31100051b1e36986ed04b208cc6e580ee80071cb42358459073e000c03a80050d5a009c15582bd045a059c0b180ef0d8e38746fd8f5f067203941238da7009e146498b46c78192087c0b1897f02c2238403a81670b6a2bbc2e4874315be0dd420d84c915da1b1c072847725ca16441738af28e870ce41af8f5f1c051cb62358459073e000c10f807505560af4116832126221d0c1a3872c8e870c8403a8e1d069a1cb61b78ade8007001435680270e5a1404001805124420d041a38dde80071d0c03a802700060ce40778f5f0f8d000e28091330da644c410f922100064c4405347c788b20aac32a850122661b54381821f004e0af41168e0f08d611641d08ddb07220c7c2f28af08e87140489986d32262087c0139311014e)) (q (ReplayFast.packedGroup 6 0x3248854b0b95da31e45868571194d2bb6585856d15d92c2e9d68b0aa7eb0b7409053478a924d1a2ecc5d9078609ba9ecc2eb059e4f629f9c26d05254fc68768781229d4fbe8f78200a7db06740cf81fca7d7324c5b1857f191d4fa62a685c8a217048c2ff857d22154dd62be8252a6570bcc9954def8a5613ca360c2f126e9089611286c11bdd4f9e0eb910aa7cb075c6cd824d272b0adc9ca530585de075c98286cd0f0e37ac96485ff0afa4b52982c2e7094a34340bc80c902464a9e9538d9aa5b705dc09192db1bc6197c98252a7856e378a122c245254d4f8e0f08248a7c30a1412453df84d60b0a9eec50b038d4f6e87687811fa60adc8a753d98416443c3c286c9229d4f5e285822aa7ab169c324510f8d7a443a8a7c2e7229d4f4e01e8118a21f443c6bc53d18d7a05b29e7c5090bed4f3604d839ca7970bac18053c98086010413c51cd8b2647329e3c1351ab94f16004811aa7870b6432a53c1a2fa4e629dfc2d900224bc49dec27d008a09ea9ddc03d03f54ee60b890e4a76f12941738178a76b0b642f8848d0ca934361738d0ca767045c89f53b189164ebe1d0846307d5317e21a842f18bd4eb62bb8c76a7570844058918ea753142c284827ea74f15f49d2c0c904994e8e21c83bb227d06fe0df827ea5a34b4433384ab274314dc30f53958cbe4e529cfc1a1033e092a9cec1e124f6019c126539b895619b28d2d2c905ce12948d2539984f24d440e251fd8c8247f29cbc65f05864e561218292a7270eec21c939189160f8a9b7d36f04994e3e09a812f00494e36917806d0491495631f9254a45f093c1248533245d4a9e04a92a6993710bc64d40c189260b5c0604c618ba231842fa538b878611b29c4c5f1238908fe0e5823ea70f1774081841e90f321e443d8024a1cb4d448728278873f0df41cf4fd3894a0b9c87687811fa54d4613c850d04f9460e13291828843128c2109350a70b0b24853538386fa0b0a9c0c4910ca94dfe3c386cd1b814df6087827ca6f712b40c0532f84ca4cba70ec38b1c394de629e85bca6ef04245b55375895a04e40c053738a6a186a9b8c61525154dbe29b861aa6db0bb433b8300a6d7119422b83e4a6d312bc87f53438a4e4d0a1fec4a307f94d9e23d810902d94d060d29340a6cb017c0318248a6c70adc1398228a6c3042420f535f89ca13ac2cb533585aa06ec99a535d8a6616629adc2d526b317bc32753578a5a154287ac2cb21e94d562ee827aa6a714b41015351876e0ff2875c2e7094a43ac964534f867e3ae29a6c265052149be165926ea677026c99d531d8596120498e530fa61e35e29a5c5f504f54d26030813ca68f150c2795345a32a15449a1c5290cd9457e247915ea683040c13c533f8a52186a5b5c2cb21ea1b145b543c5878a11b299ec2e509414cee25e8d78a6733f3c0a68edca66f01840a153358076089a6c0c1bd1b014cce031922ea383080c0fe806323811d6e01c875aa51f0bdc947533185ea43da997c1390529474624791d088fb11f41c78648a4df43d47f5810324dd4cb613380f904f14cae30a866ca65317fc6f5532788b21952992c1af04554a3e2ca8593251d4c8e7798414a1d743ac0bc4fd39bd63f4c0bc51bb88a646ea990c1a325254c7e2c88f2ca29f4b248a78d0ca63b19248888d78a54b11449525319855e09e298bc641041e0b0a942c57d0b85088e2b78207044503160629284a62b177471f531182ca099c87b40e389020b2c987816c81c3038c07040c182220302987d1111fd51b0637286c0a61b01b40f6530b8bea09f2984c10b02220092982c2b704954bde2458398a38b0b5c8e252e585aa0adc1388226a47f135c91f52c5856e0aa415e80d4a56b0adc154827a81c3038401249c3982204ac4e152a984d2176a44fc27b04fa201602281c49007200c40284f2913b227444f84f295db15bc576529384ce0092947c2d521ee442413484f2a50f122c8b683e2a50b124c0b9526f8bba0a028dcc613237149861259261049d0df61be837f042d49b617b863d0c26183406ad10901aa0b0a935c04324ed4986034922ea4ab09a4161450f8be6143a926c4db09ae187a921c22f050149063ab86d2a4670b0c884820f09e5485e0368744a42306f411551fb8036050a8fbc5d509e547d61ba836b00ca44f28f4c095042d476e0dd822aa3a712bc17c866ca3a304540b951cd8b2a13ca8dcc60d09e546d6934822aa347083c946519d9fd6040c2ee83e8a317164c946518385e20b0a8bdc1af1b1e09e28b6c4630731457e16a8115018a05ca89dc56d258944160db8202a1fb071401f8374847f15f411f422f856e08ba87dc1af0405437616a81bd20bb082c114458b8b16163c2794ffb859647422adc6390ab536f61758dbc9aaf0cfc6ab4d3d868a34f21f6c05507d933d628c8cf48d63015c3584f21868a45b238bc5170e2d39560fa926e87bf0d441ef4da185ca4ad2654c49b1b41205665488149ca7128c9844e4b894a474a71fc2d524d9389602a92168de30c2437846ef86121bba1dcc3090771098e0cd82628d27066c3494209833208221bdc30706f538861638dee9bd712946f54d79859635e270ec0392525383e02e905c9c1700dc8fd4e0788124982701c30b1ff51cbe02d872e8b0f16a428e82390aba161a267c1f9099d37fe17390ed0f0212946f581790bfe) (ReplayFast.packedGroup 6 0x532e00081f3226e52dc2cc874d224e167ca6581cf1b4636a48c28db0a99707cc89b94b70c8218f411986291b7208dc72d94c98a621682a5bc59f296e367aa63c6291bad52de3148dd70c66372414c8ffd1b8544de0fc863b0dfa44dc6e6862f1baa14343148dd70c6637246df912f09f20f1c18e83e1006e34da89bc74b0dfa07cc0fc85991b5a52dc89b8e04a98b13f41e5838b062d52de0fc864108d20b0422f8457033a0c2c6f494b71c8e465c14c84f50a1a38c47208e4507960c5c1c58e1ea96f07e40f9830b0c8218fc15a82bb033a17fc14994b709e614343138e44a98708cc2d054b79b5a0afc15a85310496390c11b8b2f06560d9459b8e3107ea055c6b38d491a8d16662cc840386161904234863f0582117c22b819d296e465c2798531080653063148df48807100ca5fc6291cb552de286914d0a3218bc6db514d8ebe3db63178e4e8b33190431e94b7297a1664119914d1b4652ec8a4852f1ed945368a68ddd229216dc6fe514d8c7e18f470786df0e1a1cec1f794bf0c5245346fa54bf8c7a13e48a487170c52168c7fa8e2a8b331664a5ec5170a3236922ccc6410c7a1d7ca5e852f0b32168c8a48deca97b18a46fa8e1309f21c5c71554bb8c5236e2a5cc6291c7152dea5b8e0d08063772a5bd4b71be213e438b8e26a96f100c3878da2a96b46342cf87711b6a43cc6d24d059c0a37a41a08cc687670e2c27f8d0507651cfe2928e250e7e3452a45c2d3291552ce10e9188a963015411a8d389deb087477a4ae9875215b457454af86760e2c27f91b10002464269cc5191a714f8615b93e0a95b15fc2ad528f8c7a4a3aa55c2cf221d527608490f522465272a54c2d521ee4c5c2cd54a780c2492aa50c0ed1e2d1ace0ab8f8c800b00c410d800529421acc26686d522655286712800524b344c436e522da942426c837834f2145074611c851f03a248b492c54a1a942421c19d90b6a9430c841a194a0a94b02ec1ce54a382a23f1a8d7c04f00f51cee29291ae84bf0e44019825f0e75528683e833d2135527e9e88784a93b107467d549b89060f8a8b9c49f097245cc6f5549988c611541f1549781da0e726d3c49d1b4d4f1600a93c4a92b02f41155493831a046aa48c16d058e2862a47c48523fe132aa46c2d30c9d522e33f865087cf120c21b83e6a4870b540d79242a913120425991211fd5521e39a86bd279a35e2913d0f5244e05e2a42c433088d520e337864ca9030b4c33e8120a8ff14ac197547d8ce63e62211c49b084612daa0bc2e51b5d355e0288d568763015c1d8518b8426462a94ec2bd055608b26d9c2e71b6536269cf8d88a4e70b5493952638246498a574c47515d140969bb89f89b0314246c047b185ca1ec2804c49d253a12da79cd479018d3b5675783511da93cce8048f331eb208dc79c5009a04a505c804547b8592191aa3cc01b023551de163816ea8eb12dc39987350f021af432c816b11ad51ce24e849f12e551c6152829495b70b1c56d401380260024063442b885622e2a37ce21157d51b63d185e50f5151ae24e849f093627faa34d02f1d4a0d0481b54678d7a11e2a32d1112579518e03691caa8c31af46bc809b05aa08b415b8de6a1d3379c6bc82b721d1517e13485eb0bb551763518554866b01bc19a545b8a7213ca10ac2150ac9512ea248eaf28963b526d3cda709714a7694e873281f703ec08d544d833a5132a2cc4950ca9515e15b826524c12b6e1658adaa8ab0034133810f2731474616b91d0a4130efc9044ff984d23fe2a29c35920e1460e0b19182a8a30c3c27784e50c36103aa27cde70e69510611b9440a893512483f8341213951360d08228a8970cfc75d5449869a0d64832541385ae4c249909412a88f0b9c5045445843a086c78a54438a12142c13d54418a3e4682a1fc47508e230faa1ed1210c8d24e623b847308e224e2a1dcde711dd4d8e16a9362a8730b6497886549b5f12746d7543789220e62a1ac267057609a41e2543385ae4c8413e827b033a4c22a18c4930731508e171941c8d470674a114177893e1a8c0bb4047836a011aa17d3c9018d50b605b8024a413099c90452e3893e4b8c0bb542b8be609eaa14c02109e5509e23a847708e624fa7fcc5eb1ff150962f5889ea1170f74845537d8bd64df2919c2d5246550261e0860b0825253e23a847708e2253aa02d4092809508e0cf81faa8431af4710541f85e618349f94113822605e2a0ec49f25c605e2922c63d04ca4912034c06700d24d32a0dc47508e630a2a0cc2d702c24a4e88492930585409611c82352049505e11e904ea697138c26b85f49fbf06740d184f109be4d2a77ecefd04423f7aa0ac4b9022605ea1cbc49f072d504e0b9802508a60402a08cea702a63dd2a07c27d0ba24c2e9a8930aa81b3e9c75381471ee9502e38a8446a3f7004c8fd540994b20b24506540789de139430f540594a2429c52c514f8f0243b410582ef229d4de61d39378844b028c2b88224a8070b8c6e041c183820e72a00c6bd1af2026c115510d9b42443489d53ff85a20c029fec1df040117de28685f6a3f347e45e653fb8b62412a9fcc1491f1947de87f91f708d94fde2eb826ea7b705740af88bc818b0b6c06253ad80da45128f5c4ad23d54dfe17793daa3f317945de500b847a402a8cbc535232d442e27191f8994f0b9c9bf84a098f3)))) (q (q (q (ReplayFast.packedGroup 6 0x33126b8c535080a18626b2cdf30c5a37925f5c4f906b248a25ebc53f22ea46ba409cdad1b9a190415f82b50c7a092469185a121ce14c470246918c820afc15a863d0a623d7c12485a0831701640c58200864f0164682807a83171a4402c82ad08be0ad415d8465033a142c6f783270a8614a42a282931026062c2078d3f06022f5a0c5c63d03162fbc5f58d618c0a398a0c5c63b0c7a1a0c342818b0281204e0ce850b1bde3592355cd3f1c350c9e0ce850b1bde204c34880590c8218fc27983271bba00b4355884586a637f2355c63f0c7a1aac30c840923a91aae6d2804f1c261aac90f4327856a0aec19383411ae20a4c72882bb056a0a4c31e91031ac215344224d6185760ad4149845f0c7a11946b0840f1a7e36ea881c8510c0a1cea728cdd71b7221142a68e510e1e396a6b8c327068218fc31e861907de1024927873ba2061cea193c63f0c7a368c29283271bea18641f7840903a63ff48b3872c864f368c29282b5057617fc90f82930dbe1c3431e885100a2181419383471bc1204e6b8869100b20674663850b1bde32fc8bf8813197545fe659852500ba32dc15f82b50c7a0aec29485270526334c1258ccf244a08dc36f917f0e1a0fbc19448139bde32fc65986410c7e18f4279881319a635640e990c5881218626acc52500ba18fc31e90c50c31204e65b8cb30c820ad431e82bb0bfe0a4ca1d8845102615346ac543b997e0cec6614def8c8218fc1858deea49f05646d551d582b2380289cc52b0401394631e935e90270afc15a857d046e092c4094d7180b239426b6c391232135662cb8cce999b05346b34bed880a188a398c3591bb91a4615d82b50522016422f84650402073434885430a8a149c29584190e62334c6dc8d711c26333471c8d3f1cc51cc615f82b504960aec14891d51aca1cc489c8d588e6318f43988bef17da45fc2bf8d6ca3ab0afc15a824b0c7a370c6d28e0d046e45fe59b8605167d35960e98d3f1c2e1b766fc834119a91a460ce82bb056a0a4402c82010a160734320863f09e60804348845f08ca0c2c20c82bb056a0a446b286dd22fe334c70983411be945fe31e8d609acb0aec15a82910a9a34fc22f84650616106431e8e631ac32144302884c9a7f18ec31e84c90d051a4615d82b50522117c232830b08321a446d28dab1b720fc442646918616074c22f8465083234fc6b88d650d22358269fc63d10a221343028cd3029e38e236ec2bb056a0a4442241d383a6331470083411bc9074e0e98cbb069637720e9c33d06ae32fa0e6c63f0c7a4cfa02cc1f3039a0ce40e986dd00b240a469f4b17962e37941a88e1a9a7f34fc15d82b50522117c31e8465226f104430e4d3f85320aec15a82911a7e0cfc6af863f0c7618f4317861b1be6135c2fa814907c234ea69fc2bb056a0a4431f863b0c7a35840a48d3f0c5e186c70884d71dc30f842fa405983a6073402c86291c260cfc6fa4b1786aa0d6c6f040598dba074c0e681f300ca0c2c01f8641057e11a415a863d033a03b4075824901320094078805929922c5a02cc30306a2358c6d48cf71a3e01648ea81970066022c8bf4b179b4633bc68d8df101160fb23b8c6291cc51b760e683390dba1dc42038ee08ee3073419c86dd0666074ca5c86dd039a0ce419981d303f20d6c85e46dd83a6073432dc65b068a0d446ee465b9bfa0cfc6f0425d8c5238aa0e9c1cd03e607e40e9865b0ee236b47028ffd0dba1bb46e682b505760a4c58b852f1c8608dc12e8e1e962f18fc31e86191bd2102419e8e308ee337346d682bf056a03ac1248d23046a2cca32dc1f903e636b46b382b5057e0aec14880eb049218f46e68d23046a2cfc22f818113221294173863b167a0ab43b88e450c4e179458b865b166a4714a1d87848ee318fc31d85f704ee05246a341d383f237340f98dad039a0ce40e98771046e08d47218f5f1a451dc607582bb056a0a4415f87709a1f190431e94c883a707cc0e68339057e0ad415d83330526074c075877184922cca0e9c1f91b9a07cc6d68237046a390ca668d22839b07e40e98771039a38123b8c1d303f244dc2cf81f30b333ff46d641cd83a607e489b859f03e636b46e685991a4608d402a81cc8b3307e40f981d31b9a44dc2cf8dad299a390c28f8337846e073a0e9d1370b3e07cc15a82bb296e16643a6912703a60a44a5a85190ee2493c19b863f08be18f42328d0f1aca017ca658d71298a3584208805d0c4605f42978d6ca98b190423482c108be115c0ce830b232e14346af8d6b1ade53146b154cb9aca117c23285ff0d22104c0e78d61046e48746b6524f8ee214648ea8d0f1ffa073c6b0823706ca3d7c6b641d383e644dca5b85990e9a449c0e985110a32493ca5e41d3a26e167ca6581d3296b07cc89b94b729a252d4a6a87e98c820afc15a863d0a5e1fa42d054b5a96a534aa6ac1f3297553460f99137296e16643a6912729a252ea927c2bb056a07cca688293061600fc320863f08ae11940ce84f31b4614340db8db71c1634cc6a480f9080e493aa68c30b0c8211a4160845f08ae067414c91971b5614346d18da91b6253146db54cba99653440438332a9a307cc89b94b70b3e535407594d0a9ab07cc6d2805729a703ac68b54cb83e644dca5b859f299603aca688da500ae345aa68c77100ba3472a67cda900ba37f2a66c0871ebd) (ReplayFast.packedGroup 6 0x371c5188cc30f9f014401692888bc3205c4228a3f0bc11aae53a85e514d9178602692b11c52140c26a832100b2190415f863f056a18ec0ce8e231b8e178428586a106da1aac3f184f30a5a149c6d4824b1c4e08dc51346ab8836190431f8e2f0d56150427985e50fb11a8631d8a610bca299a2f0c321060a18ec70f836f0a2e16cc53087cf14ce297429f85e10ad21a8251fc845102e371c518c04d2562011402c82bf055a28c470f927701da08b2518ce231c52140c28b914d0e9a449c51180ed19ed288e0198d6c908b013440b92b1108a0e2c1c68a2314621c3e2858059009a190431f819d1c9e374451f84f30a5a149c6d8870f1c9928fe3e887d906d20f2c7194a31808a013493b850b00b2190431f819d1a06332c016927d1c9a149c27980230172046a511c38d071601349588a311446332c0a6920f1ad528c602692b101da288e684862f19fd211626a804d14da1354026863b14ea179440b804d09aa016495888451c8a393c27c85170b6214fc3a6874b224e4634a574845809a1f54320863f056a0aec0ce850b09e614b42948293147d205e40b8d411462135402c804d08ae11941e383eb26d6288c4228d4694630e2c6a54a238c7a297453b843914de47bc3028d50908b145c27c80591a9634dc1c592010ebd205e26a8d41102e18fc31d85f51a820c8402c804d0c8218fc15682bb033a09f451781c7002200fc02184f3195a0dbc66e8ce70a4e353a40bc04d055a0aec9a88d4b071628c236cc50d0db11d662ff832108be0ad415d84651ace106414a83f914891cc63148de88dc30a4c51e46259c9e38cc31281ee8db3013431f863b25624dac2fa4197846e288202cc19700b21a46348834706823782348ccc3067632ea02cc19700b232fc4228ddc89ab11a422b8398864f466c661834d1bf9065e26a805f00b201840318339009a0afc15a82bb0492196c0cb8d1d1b4a370c70282350a163534688419789aa016432d806100c6017c00c804d0c8218fc0ce8691099e142c10c84f3032e168c26b865b056a0afc124845f06720aec2328291064e0cec6f48d5f1b7e353429384190db1065e15a82bf049218f42ce8197056a0afc124863d0b3a0aec3708dcd1a32367c6e985290536205a370c63d0b3a1b846d48d171b6a16bc11c8b648dc318f42ce86e11a3e34a42d7823716c91b8611a8a22832f0d146e38d1f1b52065c71346d98dc21b6469646e18dc236e46da83f904722cda370c8171cb61b661fc92628d4b3814348cde90676387a26ac33909a90c9e70f8dc71b52533c29386d91c4d094e12983271c020cec70d4327869e0cf46fe42539bba37841a18de480b30ce402c8253009a1a9202cc059099a37a402c83610c7e18f46f286291ae237d2129ccbb00b30c2c32082bf08d218fc160845f056a115c15d819d064e0d6402c872d232e13cc298869100de01ac032829b04a632ac6598817199d1a46193835906720d4426a8cc28317333c65982bf056a092c0c58cb689ab013493c41978b5a015436c4059864e0d541ac83390a1a135c27c8303056a0aec1419281009201bc0388065196633146658cd1195614643488ccf0aba08f40cb8cd3052201620cbc1970b9a1b8426a4327809a13341938cc706721a960329278899b06742858dee864f0d4c70f418b846e287a02cc63f0c7a14d45f6404d8316013419c91ed009a0c9c0c581f500b232fc3988e04809b0c9c266804d1bf913360c581f5009a0674396850d1c3e06e63178e28809b06740c5804d0a1a1cb41938e09031607d4193819d009a14343968e051b8616dc02c864108d218fc22b839906de37741c5886918aa46ac2e1404d8d4a062c0fa8059033a13340dc8b990e5a13d45f5804d0b6214fc3a691270af205346af404d9bd2359c016838b009a1d625f5c0710a72435429c80711ffd2e660dc84cd0d4a0c9c0c581f51c0a370c8a6874d224e37742bcc02d230906e62bc84cd0d4a2e640dc81b71bda3744727914d0e9a449c5f58e0b029a0f1c6a591c71ad52e662bc832703160674396862f1c211cb6320863f0616516a266c6a5064e062c0fa8059033a1334720818b03ea0c9c3528059033a13347b646d78b6e37422bcc18b03ea3902266c4cd0b6a16c46e644cd88d2115c1cc85110c8218fc2bc838b099a4414279830b06de21a22bccde91bba14546fa814d1abe103431144cd88d2115c1cc8511099a1344016838b23221c043ab85790e5a145436b8e111cbe440c31984051c6d1b5e2f286d68e5b38140388159029a38c486a8d668daf115c31e8465175a2e8c5cc860307c610e4881862f1c8d1a96193818b03ea0164320863f033a331c65f830b0a7217de35284f2864f01641938cbb0bee330a352c50d0c5e33422fbc18b03ea01641938cc709f232dc38b874d0e96449c8c68517295e332a193c18b03ea17dc19383471c3d0c9e0c581f50bee01441908de9005a1a940c581f5064d1a9602886a5231a1b5c723852123611b5e320863f0c7a14dc881861b07de075c396851d0b42390a2fbc62f03161b5c6ab85f71c6e05346b786291cbe34c620491028bef062c2fb82771aae054c0a68d451a62381c3148d508bef18fc31d85f68daf18bc6f9815902a605346f28d3b1abe0f8436b46238c7e18f429b828f0c45440e31f863d0a6e1862873c63f0c7a4dca728ccc306b6)) (q (ReplayFast.packedGroup 6 0x36b401684ff071614448c843058a3216dc5eb428d833a18fc320803706160a34726853109e614342668f6d1c810a3601b84cd1c8206e4026857d0b56170c53e4037806e382401b8ddd051a06e4000807506de135402c804d07162972146c001006e377401681b909aa0164026819d0a16382427f838b23221c043ab828d04320c1470685f70b464652182c5a724690a3601b8ddd037238241c58001005a016427f91910dfa167c285804d0c8218fc0ce9277002213cc294852d1c26487c6d240018372135401b80590c8218fc0ce80010a1613346ee828d1c120e2c18245f78c8218fc29384f310fa16fc70b428d806e00042668dc3037216d47044001806e000465f8037009a01640dc8ddd1c0a38246e1828d07bf03b4679428d8b6213e412f828d07be38347488d1c87bf52f41ef4001800217dc665868f0db238cc3168e4e8d1f019401f804d0e7517de720800180b21a3c2fb80011bd203ac69180ed1b9a0a3467f400180ca00fc02680011be21cec0ce863f0c820c2c29884f30a1a3592000c03f009a1e240ce80010e5a143402c804d0d42375472c8e911a560a340768d088d430674000872d0a1a119422b83e303720e2c2d884d50dae170c3508e348daf0164026846908be115c2328e910dae0f2c6e48d21051a03b467c46d7809a29b2000c1b9071616c418584d500b20134320863f033a1b5c29884f30a1a00046db87cf0c5a36aa3e7cdb700ca115c2328365249634cc1f58c528003146429885b109ee190431e853f0e9a449c8c28001298634e23c4c0650e770d9404445f78d1e0c2c320863f033a331c66785310bed1cc61198d0e8d1f06e43478cbb0716169c2be84d5009a1b5e2e18a728d1f06e42d3857d09aa0164026868f0dae170c398838b14e51cc627b85a70afa0afc15a873101ce093c68d8ce92962368a398c2bf055a08b4677838f043e2bba387c5a7071e087c91a46d78372169c2be84d51b7e170c1c58c648d1f06e42d38de9071637346f4857d09aa016422b84650b8631541b28e310d1e143472283e30d430f2c636468f80b2135462a857d009a0ad40ce872d21fa36b488c823716b1166615a82bb0a5214b43704567809e34e2288d1a7235d0b0602791a8837300dc6fe84cd1c3e06e401b8dfd099a387c185864108d20b0422f8457033a14348cb825c8643190415f82b50c7a165c2ce853304910c5e29985a0860b319462888750a8213ca01bc317009a00dc1828d3b25620c8218bc037062e37b2190cdf30c5e37a2182c0371bda00dc6f084d500b20134320863f0c760c5c6f4851709ee16c429f874b060a1f445338a5d14ca15dc50785c3064246ac8b78da28643016402681bd145d0c1601b831700b20c841b5830509ae14446fa85671ab2368a2b3cd310292357a288c037062e1cc2182c317006e37a4a608037062e37a427b8de10c8218fc0ce830509e614dc2978da31a7a37c2182c321062e0dac01b8de909ee145c02c8de10b6214fc3a584d5060a013431f863b0fc61e243ea87df0ad21a3c2e485c3143a10e42ef85f51be50c5e01b84d500b20134320863f0c7606742858a5f062e14446fa852909e61f8c3ea856d0fbd14460ce804d00b200dc28583171bc218f46df85b5152e4d5c302873b1b450c5e320863f0a821f5c279403789aa0c1402c804d0c8218fc31d863d033a0c5c01b86d709fe166428586a10716297453a87d50fa629dc8c884f30dfa144429385290a8229cc2d385671cb6180434746a18b32142c36b84ff062e00dc08184d500b201340ce86a10d560f1c9b5831d0dfa46340a98cc3007e0da48f18d4d1ac61cbc71546ab8c7e18ec2fa46a18206190431f84570c7611941f58e290d420f3c3558a870fb215b427985411509166636b8317006e040c26a8059009a115c31d84650b3214341f5870f0a2e1f3c71483cf150e29b42b6914a8f9f461488d8a448e1f387c722838b079e29b22ccc6d709fe0c5c01b84d500b20134320863f0e1e1f3c70f838b0faa464453986fd0b4e167c72191ab0b311f3e38786d709aa01343e7838b0b6229ca3e7c5170dae0c5c02c863f0c76371c2d987ce8e1f1b5c27f8317006e016431f863b0b46204c28b853f22961d341e383cf224e461438748138b461b5c27f8317006e13541908059009a190415f863f055a387c1c58a5d0faa46441b78701007e1d5c0e28219246a390c8d5822d01ce204a36bc6d71c451f3e8a583c7079e1c3e2fa8e288daf1b5c36c831702061b5c9b5832100b2013472783cf14c20db4387836a8daf0c5c36b87cf0206013415682bb1c9e0f3c13e8a348f9f18fc31d850d0be91b5e18b810300b2013422b846507d61b5c3e7843914bd1f3e02687cf14f618f43028a808f9f18f472091ef03dd1b5e1e385170dae452a2f0c38d14d50c5e422804d102e4ac423284570bc20f8c1e384d500b218fc31d863d0f9e28c451f838b14ba29dc18b8439087a449c537874d0c0a29147248e470d0628742e14a458a2e16c48a44a3f809a4ac472787cf0c5e3902518c4f90a0639123e7c3c7009a4ac45188a3f0f9e140c7274a3f8a16016402682b505760da41d18d4d052a28f23e7c0590f9e332a518c50b00b20134320863f0c7618f40ce838b14ba1f5453b8439087a13cc53785290a8218143418e62908b013440b92b10bc20f1c02c8e290a06) (ReplayFast.packedGroup 6 0x1607680eb1e1600147a441ab8d221f540d5831f013635e4362877f1fd617743ea82cb02d20044186801f214e224c41d92f71afa031a281c359269d0c7e1c980230032004400f831f06220e7443c431f8faa0e4c27584e509ba0c2c2778813063e1b143bf8ced257a0e444018f0906820cfc1158e6903f23c4a18fc8130faa13ac27284dd09de43d4710810310061f6441d41ab87260c2c22387350d7a43bc3e990f51af23fac676802f0136140c1ce831f0e0a1a640d58093105a06bc3fc821f206e51a419f81f920851a46348887b013635e435e8735088e222a43dc691205e3c0c83a821f0faa1ff499288308d230e4c185869110f6419c1af8eab01da0c2c780906911330e7444c487b8d220c2c1c9906f110e3aac26e833923e241ac44e80e910f522761859069205a376c6ee801900223c041ce838f043e00dc3fc91b5201921ee348830b072641944438ddb1bba120445080ee8d230e4c3ea887b068e1204443869119722274450c09b1af21af439a888b06720e9425b849921fe21d42458444913b3acc1ce8e6511330e3c43a488781da0e7443a83a5111521ee1a283470672139426e830b245a3abc83f81f7202240c402e85250a9e47c42d19083210208dc3c1817c8fbb03b478247d587260ce400c801101120e4c3ea87dc90c3217475583431d5921761a7833d1d711f7619c84e509ba0c2c3ee8ead1d720cfc42e47dd8672139426e830b0fba0cec1a885551d791f7619c84e509ba0c2c75583450aaa3ac23eac3930672139426e830b0fba1f5439a868f088e0d4c1a3835f0aaa419a347c3570d1d1f5635e88611af2026c1ce87d490c30e4c19c84e509ba0c2c3e887d320c60d3442ec55525bd1f6616a81af22020adc13c47178e2e43d2371c26505aa4ada359d4651c410f9639a8446875f06640cd86e287270f943de8393112604243de839307ca2dac4494393875e0e4c1e6c4c9097e13147168e2f21fd0e4e1d786b30726386c70c885d216d0e4e1f2886d06160db40438393079a1f62359c3e502d2008c008811b075e218426386b290c3131c85b485d898243fa1f2c86d10ba10f41f2485d8f7a222a422c2cd103b09946f347bd875e52143de948710e91ef61c987bd0e6a1f4e35e90ef1af20e4467647bd875e52123a7c0c91ca51c6ea33873487270ebc3de874f0fa6026c1d7864309ba0c34277839310ea45e42fa871b11050e4e1d787bd0e9e52141d787bd0e9e0e4c0518735103a21b441e884528c21ff2422c4dd0022071ca0087ee907b0c2c98d481d900e518441e47d39af2113635e873529090e4e165848115d244ec2b6844d07251ef683e8de11bbe1f3a3a7c74f10da0c2c1b680870fb91d3e1d7856711151c6e2f290788cc3139427786610c31159e264907c875f21b41d7871b0ace4ddc42245678ace1c6c9bb88128e37159c9bb871b1126064442e471b8e9e159c3e8871b0d9213ac27284dd09de10f43e9877d097a35e4710809b100620ec43088990f7a49d440e47bd90f637043de487b85c61ef60c387bc8fa70b2c27584e509ba13bc89d889d0fa6061c43047d39132008c00c87bd027e329c0958fb710c219dc450471b887610e49bb88928acf1d3c20d84810ace1f4439a87d308724ddc44145678e9e12042b3873526ee21ea2b3c6bd1af2026c1ce8874875f21b43a784810e764ddc422881310f61cd435e8d7901360e743b1886d0e9e1cec9bb88451026120443d873521de33b435e8d790ace1c0438d85a3075d21ee20d87d30872220a422c74f087a288c43b481391261a8443d47d38fa612da3a7c30b06d6204c3a783e50a9a21123a7c30b06d6204c2a6874f0fb9204e3a7830b06da204c4438a23890a4bca443c169004600441f2811b110e21f444a873b02123e04076838f1dd1221e0b4802300220f9408d82cb110e1b143bf8ced227616d443b81091ee60f347ba488788f2220a409c2cb09d6139426e802300320044277801f113a204c43c873b227615b43be9081097a205e0ab90f4902713ac27284dd09de1a8444984790d8a1dfc37d91f310051f3e26084c721fd1d3e40987cf0e6a1af43a787d11af2026c1ce847910ed204e185836b061e126424f849d0fa6103c409854d102e18543e54845a6ee1f6240bd3010616514409c87c290270c2c1b587e386da139426e87df810e15423e9c49b110d1f46165847d8d7a43bc23e8d788f9f12043c4c433096d1d8e43a83a911191d3e35e90ef233a43d239dc38d07164c7238bd11119d90f9618784830e2e0f94396c5dd0206038a38bc30f29351b6631e84a921fd1b5e08185dd07d51ac604d931c879b0f2c1e680e28d430c3497b468f86160d741a59062863f0f3c18f462da0a20fe47d3457b81da3c44049821b2081134671284d10af514fe27d853e8bef022c3584579859215bc23a86488acf13fc5114511843e337a27bc3a918a1135619d8ff71c39133627d871688072a3c29e8a62851b00e418e41b9890e522a0c5c6331c91016631486331c71013e6e18dd707e23722026c293031500de0278cde800300dc02c804d1de601c429c84cd000201d415a82bb23da44f41ba84070e9d01661468037099a00040dc805909aa16c427b84031b7e368c02785670ec608cc6878df0880706e41468059000200dc26684d50b6215e4893874d19ea100c6cf44d59bd2))) (q (q (ReplayFast.packedGroup 6 0xf340c98d37059e082c9af82f7079a18f427284dd06161e6c696836f0aa234e4074824903ea417269cc2cf045934b607582cf041634b23cdc2cf04160bdc445863d09ca13742a7879b19a603ac696c0ed1a5a09223cdcd0f0f3534de27584e50b351ef6204828f280d1e6e3cd87bd10e134d604d911e823f047c86646d9890e1b62699c67327e934b627284dd0032004400180ef044e07cc93343cd879a1f7a695c001045121e6173900887cb0f9443c4d29813605aa682c3271a093486163821f02dd0896163822498a719cc1698c529a2304247c84d09914e0e4c3d547c3893a127c3e147a58cc61e9434547df89ca137418587df1a11343e169867306013426002886c99f3220c86347df86da1f7c1b54cf5853a4d9a426c1531ecd1ed6426812b0f6933be18683990ec5339e1768bec99bb0b6c54348218f260e4c4104cd38616334c96f833f069b0d347564cd38616418c28190908e271c4c39c4cd1884a04aca0e4a3f85ee28fa65fd4210e6929ce0b18a72997b448c9b34cb98d221e82659c433216d3146628878a995b0bb451f82a926d932ae23a847310fd31b624f87ba98ab122c1f5483190b61a3c4184c5385da0c02628c3930f811f5e3eb887497db0b341804beb85da19dc5eb47d7874a21b441e87d697af0b3c1804b9988ee11cc3ce4b59a6320c02577cfcb1f4e3eec79487431dd92a5e0009266950f02e48834a738c7a4da2537c2dd225129b624892f294d70c34a184a618176474252ec48d148b19f49664a3f8b22093a51ac20704aa3fea518c67d0e45226e24980bb02e5226616f8172912f0bdc88c4893859a4aaa432c30d017a447a3d2c63b02c2125487f411f823e1e9443287a0910741f41c88f1690f31e743d48011003e031c3c892bd0aee1df48468f230e2a0e342234865891a1a42419c26510570ba414843e5872621fc008801f018e202c0518e211e0e3c8c35e838b07c91e9608f87a50922008c008811b0f4220ac419883785ba193a419cf8d1f06004400f80c71dd60e3443a482b8212220a3d2d46d0d230e4c44743cf85ca402208fc0230022047c87f8161055637dc328882b0d22046c1e78d528d231e946fb830b1c2a058421c8691067638b23d2c16102c6008c00c813f1ae61e941c9889b02561f023d2c7a502561e2a415c2ab0ca237dc0b0830f07c638ec1e587a2879f0f3c3d1c89707261e8a08fcdf900020ab415d8023002220ac1e383cf1aaa09ec08f482b90ca000415682bb1066000415682bb04f620dc21c8879105520de31e884309ca13bc30c8d61106d21e61858e171bf20cec717483384f620ca432cdf9061e21841f18e3d079610cc44948618322216a41dc1f9038d200e24384a90ce2132a3f1c08706d912260b084890db11d8635390fe8e0b220495e880c8d6f0c2c3f1469190e20e4c3cd462d8c5a21f42bb88068c5b15b42b787f88b0f18b481c431fa0763f6c1108ef883a31e641c9886481a30bac8cc4005800a0ce427284dd0d2207442a78705000a200c1a1869103a20c7c81785bf20ee41d407580ed1e7e3c0c02b85870472022c3b086b701a1200e348831f061641a483180ed11323c02348c005063e0ce400c8011067a0d3c34880888fb31404a594705861648b20e8c30b03a2419c1ad906283a30d241a19072800b0c7c1858879000a200c0fb886110764044382922d0b46200c2df87d9210215740e84a23890e129c2654705800a1c14401483b800a0cec8578005063e21e440181f7067640640fc883b10c221ec450c0eb1e9921ee10e873e83a314740e8400586160c7c8328879000a405c0fb887a910f03b47854005861641944438fed063e423c81c80ed000a0e34785489d85e64f92443c30b20ca21e418f81f910f742741a8908e90f30c7c19c8877803200440444861a0820cec818483b8616361c049481384363c6a401c80320e20cfc8564803868a0cec83f47d9a1620cec84147d5a8161df23e9c18502791f3ea24834b06c20d5c8334753895611b239dc33d06923ac2347c2cd26d90c7e18f868e8e1f09dc115468f86161a3c7578ebb06763b1a347c30b0d1e0d1c1a990648d1f0c2c8388341211d131e2f2887687270e4c0d584c706160c34187868f079a132425f84c50676385470b846c8d1f0c2c3878d350d1d1c3e18582528d1f0c2c3e7922c898f0c2c186830f0d1e48b426384c104a634d4236468f899212fc2628df91bee43fa200c4010cc1074602e8237249205f20d5c3930672139426e830b0faa06ac3478691069e0d6c833854f06161f540d5868f07261a441a7831f06b6419c81681f7201a106c91685a30b7e41ac834855d03a203ac79e4691863e0c2c8318355212207e40fb8093202a40dc01c85070d22425411b870f0b46424c10e8a1729651c3e185906306aa4244382c3390d33139426e854e8d230c2c83183552122106c916833909ba47c2347c393063e0c2c20d922d067213741a1833d069241cc0fc81f70126403c817805d0d1e47c483b468fa0ea087466f431f8d1e0c2c43041ab87260ce427284dd06161a440d583530e760cec1a888871d8a3af42a791f10b463b047518ebf09fe0c7c7478039043a46249209234863f13fc2ae830b06a60d4419d8ebd197e32f400c801124d23a6428f81d11cda0c7c3a9859f066d0c7e185870f01d2399a0e8c05503a1) (ReplayFast.packedGroup 6 0x64444583ab111900460088005290232e200cc2c726cd004653580058322222c00c826f0032139426e80110aaa001483a801f012600e4283830b2126004401181f71d9641141a0805124421f5c78a4023800a41d400f80930a0e047c860830b2126407402e8023208a08dc0be86db22b644cc78a80e7049a206a011c1fb003f047c00290c10616424c28e9075002207d42679045203a3b2c11b8341005a0b02008c0050032047c1859093218241d485c833f0f6a32d48224005800a007c08f80110b66470a008c25f000a006408f80350356008c669801f0322222c26e830b002221f41d0830d012607240f993b523922254188907720c6403c02e82372341097e0028019023e00d40d5802310ee334a0d5c67d0b8100d600287b509d5001600c81911116047c01a88310b8a19f465587a5000a106c12f880b101a127425987330fe21fbc174826503563f4c27f879084bf06444458035023e171433e80190f4a001420d8cab1062097c440887f093a12cc39a90ef28f621242ee84c7105a09940d591c50f39097e00c8035023e171433e87a5000a106c0c8888b195620c42bb88a7093a12cc39a86bd0aee38840c687a8806b006434c401f80321ed408f90bb20e6007c82140238fea21a42b8886e803f13ac26e80110b5221f443788070622087444a8093276a072200cc4dd0616004424b825f06de006404980870389006624b8019003e097c24b8023006a1ff410e9042806b008c01a8497023e0a34823830d843a16cc403428d804600d42d2888c8047125c12f90b906161a9c00c836b0d4218bc861864b21fe18a420081ee80330c2c12f836b09ba00d424b83390d4206440118019061a13bc27583cd0d4e424c83a90b90a0e1a0c31790c30bea0f1c1ee843921160a3453986610dfa04fc0f7918d0e5e3f1212fc03504be1ada36cc2210436411200fc011003e4afc86380c711061b6478b44ff830a1eba12fc4ff031a097a27fc369006a125c1e68019003e0b4c3de8301030e0bac072425f86d2106c01a84970322222c3de81870192111c399873521da1af412f86730ec21eac4408e211019097e5cc84eb18a23b2c0a692e2806b125c0c8888b0022007c418818d018e2e643da80350cfa097c20d836901de0324382425f8022007c06383390866047c83890af208242c412f8f10806b1ed424b80110322222c0c6801f018e32cc00884dd107a0714049833900460da43e58397023200d4185909b1e2e41f48258ed30a0e4c4a12fc4ff04bd1d8668687b70f1638843d744978322222c3b188310ec2106c24b87b506d21ef406481870f76511c4484705830e314463687048faf03a43de4705941212dc1738735114e43bc38247bd8022007c3de80ee8f6b047c2e1476186720644445830b0022007c1b6876105a61d8c0c68831086619f406380eb030e45dc08f84e50616008c00c84ef0c3604f420a87b515dd1d86185836d06d6133c0c8888b08661d84008801f209a40043fe821b1e361ef60c680c68f6300046c58d7f0796365a3d2c8690fea15dc43847a381d20e6a350c457061a0e64350479b8d36192236cc2210ff11a860c8888b0d4218ec3b086d88f330004049821d1b8d1d8644788750aee1ff236cc7d71c451a8631d845719de13ac7114691857e34aa33cc34506be3aaa32ec57f1035047e08f88611115130e96487b10cb9047e08f818710b509be43a83a510d9047e08f826f0afa10cc3dd82e72012125e239887489133b8413c411f8912047c418883d0fc9122608f883110e609bc44083a510ce122433e818d1a11122624480ed19f1122608f830b19a616fc1f2d07d21360d0476943a186160e94821902f067e40da1cbc2cd22ed0c3e10e8ef684df0c34536839928620e748f987a1013611bc08f8831096234240d5849d10160b1c0b781d18d7a1cd43c4411f861a047ca1b8691023e29ac3d0411f90c2222c3b1830f04de4d7c3ef8011061a007c08f848903a20e8490680c683a3121c36c82ab2251047e08f826f0fbe106c44583e50fe6111c39a81d10d7a0c343cc8397058e11dc69a816e87cb0c3c137830d28624afc1e6c4eb218d0c3e08f826f26be1f7c20d8663061e130c44587a50d16124422387350d7a0e5e3cc87f31c42214a187c63d21fe1a9c97988630fe615c4429411f823e06340c8830f04de1f7c445841b25e60f3208fc30f072e063426e84ef08a20f942fa811e87cb314c9af43a18c7a12a4262830d21fe0e8427586a6861f4d7c31e826f031a0e5c33186790ce60c3c24b84eb0ec10c3e0c3935f0cf2222c1cb818d0ce6253c331865f0fbe106c185830f087e1e8c2238c5108321cd4091839d0d7a43bca0e809b053a05bc85387a8872f06349af826f0c7a1f7c18686a107ca19e43398187072e43fc353839909d50e5e445841b09161e6c3c8878b0f3a0e5c3d4479b891611bc445841b0726202c43f87c1093e32fc259462d8f4e0e4c45144eb8c5a228c405857110fd0f961f2848d25990f96137818d0fbe106c275848309160f9444544eb89d6064444546a1a6be12a4445866308a213ae0c6826f0fbe106c35083cda59a0f92137c26f05b613ac2728a870b3509be9af863d0fbe13ac27284dd0046006400884ef079a1e6c0b182f9030e166c10580df049235743de8d930d160b7411482c324ce06bc9f0826e8f37)) (q (ReplayFast.packedGroup 6 0x115c31d863d0576119426484890d0e111413d83eb007a0c0c07c85fd0b4a1f4a0d3c18b08be0ad422b82bb08ca069c90584c9091211141f583030522073493284188607018c0fb924a834f117c15a82bb08ca069c0e68337052247b420841cf8a5a07dc99941a7856a117c232841305760a5418d825317d106560c58001055a0aec27581cf03fa065413c80ed1a8e00046c68dcd057e11a4156845f08ae18ec31e846519fe089c8aa821b15762af446d8157029212047188d67099234c455b8e47093a12dc39a90ef0c4e3faa0cac4eb0002073c0fe806327da3734002803d000236340ca82bf08d203ac0768d23013233fc04580250062086c07880f9034e359c36780530d1a0c0c6f441cf8c3628bc30d84eb00020ab415d8279007a02240318065039e381230dc66109d6186c0328001055a0aec92582788c3718fc15a863d057647b435083330a6a0a4430d46a1856a0aec1498a2a89d700041018cc70d6e387c35291ed0d4213ac72346b780023634663802b040637347028d0500a2073c6f4850702a648846a38cff0d6e391c3ad87588d6f3f5c66641cf9b9a0afc15a8dad09d6391c6ac852f039e390a352c3531bd11a861998ccc8d3339441af83611c35198632d86a48cbb37346e383451b85192e67f8cf7068a33ca316cd1f068a3472315cdad1b4a0d146d4462388d2117c22b8465046a349a28ec0011962087466544ff8f32388a277c00109fe13bc6c844ff843a086c68142c1846e00a416044ef843e33920cbc25308ca115c1f187b118ad00de15f82b5049600041568229006e13bc0cb84ff1c360d4c66244ff86ae0d3c6614197941e13fc10e81971b6113fe232845707c600046bb87b1046e2d42277c001057e0ab41148ccf1c6a389c277835d141d00de0008da31bda32ec6bf8df1043a00da26acd9f1b8e374426a8dbe89ef32345b0857f1911013e232845f081e37240278dc706863162277c0011b2a087472643378c7e18f42948618839f092c0cb418b839e062c0e68e630c4e18ac73084891c79062e000863f055a18ec31e82bb1c92062c31787711c7a398430d8c6109ae13da0e7c4ff09de001427f819f039e00046ce8641057e18fc15682bb066e392429684f328861b7472b8dd9045208745564337839e335419b84ff051e1dc227fc0011b3a073c66a802b056a18f415d8dbb05260a441998e171ffa1b6c8ad929102b2398471e840923de2d3c7244337829a35d20e7c2bf08be0ad415d84651bb2073c02f806300ca018469782491b76385c6ba8291046a13fc66d8e62839f073c19b851d00020ab422b863b057611942448e6104f616940fb924b14720fac3b645a58c7e0ad431e82bb05260a4429490c48913000431f82ad0c760aec244451d866e073c00082ad0c7e18ec15d851d0913142424493ce8a3b073473186271cc113de8e783e104f10cde72481cf066e0a6470b85170002367427d8dd91bf200e419f81ad22b61d343af8e5689df47b470b43378ee239220e7c1cf1b7647b431f845f0c7a119419b8765081d0cde71e84ef0c460cda277ce3d02a235d20e7ce3d039e35d42778e170a3a1d1a277c2b50576072c14890e71aea072c71e800108be1194731841307ea1dbc0fe9262839f38f40e78333066f18ac73141cf9bb238f40e786df0e1a385c27b84ef1cba147487983368a3b0d0c71744ff800218fc31e8a1f267e470227bc1cb1c7a117c15a82bb08ca0a4c2078d4902ae3552277c1cb0fd1073e0e78e170a4a389419bc0eb1a5d073e1998e630a460cdc0e787311cb913ae15a82bb09cb17fc37044dd877610dc1f144cf821205aa047c005045a08a40479150898f0014177820b04ca43e49888167253a4f24012806927c5130e176939a89670adc1548278892f086c56f40b3800a02b4a1640a9800a02cc0544319800a3324001407b805a0c6403d4401801a475a1eec5d127e50f361c283a509ee31721c9c393079a3c441c58f04879b0e3c1c89070872742bc78d838d210105de1328fd2823f037c17a9140800b001442d40e785e619aa002c18d07ba10040c8888b030e0f343e184b90e661e040738005092e047c1c98d090f8236846d98820823f061c31d87bb07ba10040c8888b030e0f343e184b90e661e04073811f09663684448411f87ba10040c8888b030e0f343e184b90e6a1af439990ed000a0b3c08f82eb237e082c12f8db3019205dc0bd8123053a2144421816d25160a1c0a380eb198112ce3c088230cba130a24bc3dd080206444458187079a1f0c25c87330f02039c00287ab0f1636846d98792880300140c8888b08ea11dc239818d0f3a21943d443cd831a0f343398cb8879b0bb45eb800481cf100407383cd114a0bb40c68d0f0c5910060738191111611dc0c687a6879b039c0c387bf05ce0644445849f07ba001408f84b90e6643b43c0817b019246fc1e6881e87bb039c002819111161d8c0c6886519710f366d0888c806b12bc01a43a18866505a186c2e925150c2e24e8da0851b0b94a56426f9e76402c830425f85d644620d5c0b9044d039e0c68cb9023e19f42e240358ce6194a011c5e528f5007e1738dc0802311d4a3d40058ffa00145358005073a00440c8888b01360c2c076818706da106c3d08c6d08ee0b1c974816e802321b400884e509ba008c2a7801f19a5008ea4b8004803f) (q (ReplayFast.packedGroup 6 0x10c12f845308a20c9c8de818701da03a412e824900e201b41b784190806317c22289c31f91013e10586c3037a0c840e982eb2622010c19383df059a0e64027830087330c84175820b059a49540e9910921ba0c5c07491be86430b34883425fa6ae465412f42718416074c16682eb04e24b9494e82c280e301ac038824884e30bac10586c3059a074c13882c306424d940d78277264e118422c846702c6513426381bd00824c441938171060203a40c88249023614cc779806d07c617f421c84190aaa197c40a839912cd17f677982eb059a0c04221836f0b7e4d5a22bc7cf2896217439d8eaa873329a453393d911950386127939f01c1074e16682bb000209e41758301006e190415f863f0c7618f40c8818d030e0e6422b8117021e1a0c34885fd032e074c9cf85c30a82017a0e9c0010c8218fc0e983170b7e07f43e245fd81d20c9c0e9824888af0bac166818d030e0e6415d80010d5609ea1ccc2bb000209e4081827b057e11a422b863b0c7a17cc34883990bfa065c31088e30c364fc435d90f515f9188658a8b0526ee23aa30dc98b16d6260a2fed42f279251e22f3c1f326651696109928c8b3306345f1458b8a1244ba2bbc49b09e514fe308860b00bd14762128cfa8a2b12ac332442182561082289c4a90b39029e10f80a689ff17c489a44fb80d60cc2279c471096d13be1db849b07f5044e24f81130969001600290f089d70014a1944e7800a48ca272c005287113560029320899b0014a094497800a4a4a244c0052831117e0029308882f00149c743ff800a4732070c00501c10f7e002928e81ab001406a43cb800a4b1219bc00523710cce002926c864f00146c44321800a332218bc0050b150c1600292fa856b0014978410d800a043212ec0052565094e002841683ff00148db41d3800a46aa0c5c0050bcd017e00284f2804b00140124059859a2d62026c03f107500de15d863d056a01640e9804d03fe062c02f803701d60c9a0ffc3330522350a026c18b00be00dc0e980eb064e3d7c026835f04b90136000853b03fa0aec15a804c8317017c0e98059006e14ec0c58001057e18fc15a81fd049207fc12983051b3e345c11c8db5143a101431543058a7618fc1828d19047a374c50e84050cb90c1631f82350c462874202862c84a700dc31d8a270c7a28a42ff80590836062c317825309922892129c475093a36bc25b829d287907fe15f82b50492000429d81fd05760a4ca5d8a1f298e08d468d83511a3d017e0e980370a7600040fe80590316094c0e982b50576139431e81d314d2127402c841b0c76299c23a84b70e661e0402f82bf056a505c32c93751441017e01b81d30a76000402f81ff057e0ab40748227032e283a129c4c914c507a623a849d0f35017e01b81d30a76000415682bb00be07f49258279145d074e01b853b0002074c101830514bd074e18281e9006e01648f681d304a603b400083171af6374c6e18dc7066e356a18bc001062e38346ca8d071c4e0c84266431780020c5c04990e319ed0c5e000846908be115c2328317230e33943a180eb1a250c5e27d90e319e60c5c670433789f60c5e02d8f2084a707a412941d384a634c48f680eb03a6531c18b94be86431d348ad92ac862f00042d683210e9a0c5c8ad8d83255a0f7a190c0010a7e18a46cc431780021d343a5915b231a43cc68992ad01da3362182c03723da196a129c6410c7a0c5a0f4c03723da07a41938005031600dc02c853b000207a4101819f0c8218fc15682bb099228f40f184f3145e50ac22241e9831600dc02c81e90836000415f82ad056a18ec31e84c901da188411380eb030e093c2be819715c62b94573897d08ea21e20f4cd3f0b4608cc8f6853b000211a422f845708ca1974076864b092e461c1a2809283a714542898e5a834f496c14a81e8832b03e41ff4059832a00dc8f6863f08be18f4232876500b1065601b81950d3200dc0ca80010c6633146e48d8b1b5613ec01583051c35065600080370a7607f415682bb032a529c13c8b17145d065615a82bb0522016422f863d08ca439c89b408981120654557856d157106562bb856f175102265d58abb0ae22f4201bc1950316000432082bf0c7e0ab40448253006e34fc114830303a6069c00082bf055a08a45178a0b09fe0d4c6f6821d1afd074e65b81d31b8d0c0e00286a3268d074e51783531b7d069e28e8a0a806f18ec0c5863d034e00dc2a481cd8d0a013e0c88682806f119431d863f04a64f3c22b83e30aae16fc01b8dc91baa371c6df8cb707960d745ce4037809e47b401b404f80020afc15682290c7e117c31e846503a607343b2804f000218941818cb102b2362a181c21d141d07360008037039a35ea0d3c0050002190431f81a684a7001400086410c7e0ab415d827b288612240d3c1a71bde13cc29687e703a6150c2cc41a789ce5172027c04f1b85065e00084ef1af633ac1108dd0811306540c582bf056a069c044852d03ee4c34075824f0b7e0c82044c18b034e0c0c04482bb056a0a4c199852901da065c129886a832f001415f82ad0002089c320863f057613cc284944304a6065c0e684ef1559073626a8dc28113117c23281cd0112188494a840f030e0502044c6410c7e18ec31e8337000a0184044819103121a1409e85430a9250a219bc18923b10c0e0308001055a) (ReplayFast.packedGroup 6 0x1a52070c1d71b3603ac10040c385ea058c16a820b21ba49d492a865d01860b0498880e08f7b177432247bb8ede43d2324c47712a9075618382c90e661cd43c090ef259237aca3d86490b9a146c27e856b03a91ee6219925e8f6f075c44e80c925b51ed609185ff061a2c8a3d9d37f0e651ec618694630cc11ebe3c093288f531cb413d40fd81fa1ea23d6c475250a40223d5d0a722420b423d4c06d02851e9e132944e8d5f014c06584818d7a43bc18382cb090243d40b7913b01e600bc35747a5859a09946f3879e8f4332fc6fd479f8d921e146f593b70f1b17fc091830c82ef0ba40bb4771891602cc8ee46ab89ca1e32183c859060e061c3dc44ad8c2a0c32183c4ad093e1dc423b879f060e12dc150829f0e6a507435e86aa8f3f10cc256479d860a0512246c5470b91062e246818b0c991e6e179860d0cd91e661e092a886431624190476d8c2a097a256c76d11110ad625682b503011e5e107820d20091e5632f91288f2719f41cb47918776123c2f8811507d51e3e1799370817f163405f478d89560eec17c82b523a606048f5841908723d7a184c2f90c2a4cba183c309060e057c24f871881af036c06b80248f1717741184775891a18923b8c79f031a21623b7c10311251db60c888588ecb4d0c2a743e7a1de1af487a83e71fd510de25384368ec717c4118474b8e96177494347618c2e12ec02f475f8ada33b23adc2cd23591d662f5805e8acb43b43c085648e9b19bc95f474b8916038c7f581030efa4cec8ee474780d61dba3a1c4870ca91a66a2286988e770b4c311c4910c451b660ab8e748d87037c12646a383e61b6200bc0170d4518b600b86c28c57005c315453f802e18b2138c01704e1139600b853e815f005c05744c7802e131a047c017011d02a600b80a88167005c0594005802e0012266c01709c9117e00b84cc882f005c8fb43ff802e117a19bc017082d0c5e00b83fe860b005c19b42c1802e0c5a15ac0170609097600b82b4821b005c0864253802e09720d1c01704a5062e00b818a80bf005c02f4025802e00920d0c51f0581067e248864c833b052c0aa8e82802f005c413873b0342068c880819f033a349239dc0170f991cc616c85fa88c30acc230866a8063022c01846f98f0243b425281790df237aa21bc3bb086e104a397c1bb09a91436031803f0a1a2a5a145c28b050a0b0a003c0530116001a386c26b259d1c163ec821d142d1bf62ee930e8dc30b7ca2c46df8a12193236ec00d0012050a36cc03f24fd1b0e0b2825d25391ade24d8a7a8d5705240b646a58ada4c72351c2ef041609240f0863b05ba1a8412e816527bd1a8616e91068d3702e48e846998db23bea348c231256208aa346c2f3272913be20e84ee89ff123427f44cf88f6133a33fc1632661140e1a8850284470954111466580023952233c48308cd0c86337832084bf0bdc12f466185d2458226ec48309b90656020819487970ac41e545998b32247a026c50b0099197615686908cb70b5c9dc465985ee4b42325c2b928690abe1579456801f003c9df42238592088a320c26926f918ce17493fe87970afc1e5462d895645c42d2853e8c5712ac29f86688c4b0b4c311426d84da176a311c6732251188633781208c3711d423b88d5031a29622fec2dd240507460e88f61046a40aa16dc2f7058506ae16d81aa8acb343411c92c8806300c43e39188802f17f400b43e78bba0f9a278cd0d274e4b2226fc4912905119e25384370995100e24f843308ea12da1f3c10307cd0c3e11e8239200d0b4621684f28347005c42b4021892a226200bc2d1002e0ba415281a3033a09ec13c830f0be2003c0109492861f040c2ee84df09e2213c2fa811508cd0b4600b82e9104907462be826f047208dc79a4197840e1dd200ec57d0b89005e00e80170c7620fc00b801d0322061c31e883910821ecc23a843305ce507441281230ac9007600b82ad0c76068c0ce801d0d4609ec13c8fdf0bba040c08a80ed032e2024071878e803b005c156863b034606743f0818d04f609e4396878c802f0744201800f003a005c0d081a305a60b0c00180c708d650da0e8c1d1061e0b4416687ec85a30744168830f8342005c0d187f705850b4617f81d105a203b40ce861b061e3bfc30dc19d0442087c7f041d18c420c040d081a305fe0b0c00b8003013605840b186a303221eb43c687e11af21f6c24f848103a10b4635391090c42186c16882cd0f2a20fc04381870322120441487b3107210c424f869b19d918860cf819d03f6186e16687c88bfb0b3ca264565833e068c415446781c61e5a22ac45508ce3e141a98f7888cf0d041a38f7a88ab39e473b833b1cf5100e0b0863b05be44221ccc68922510c86190866b08a2117489482a90ac90c8615282b1225211542b24271866e45aa05fc6110a2902be177820b02c20b6c161826b220e02bc05f802484bf164433641d383ae4582027c16502ce009467192fc8087074c166827100860ae413c819d035e131c5204043864202f40e982eb059a442410586c3037a4954190931100860c9c18b804f21f2097c60183a917e1097e10581d306420bac1669109262209c407680e904ba0924036807180e23a140a98f6480e305240a68e7a809f0bac1668301009e19fc1cc832103a643e487b820b24aa442498886c31b1e4d8c9da8655037a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42c48208f4d047209443adc0ef1d8e026c0a9816b11e909460438a1e80b30164080947d04a20e945f4425182021dd402c8673096211146594059820212ac33986530ea212ac33982ed0cd2182c31284590ca61dd4169863b04a213642b0948d0bf60b0c139827500b11d46246862a8e9b061c0804081810220f2315c6770c551aae2da88268aef0b5495c441d883a15da286c2e90eb507ce0f9850c850b0a149d642b38416366a0e9c2ef03a5013e159804e898f0b54263464f81d2219209cc66f06420b6412e864e8203040409c8c21074a307a1d0c9930742275a09cc74d020204e43a886aa90eb05440bc4751a836308461a89cd168610cc20182e31412507439a80c9024643bc95e8b8b15a60b5c05c80ef010a01fc22f820d04591aae6108c35139a249c23ec403059611f439a413983060404387874d283630842588c35124e1acc9bb8ad3171630b4355868702711aae43a86aa8e9b30843a6875125c227345a19253186e0b9c239843310de2824a0e84b71b5e16042c180cd0196049439a8725186e1804239888d0f222e2a446c855185a0c4c37085dd02920f52439ce2115a51d463a88c2090df10cc804465185b2097432847518e9a21ba09ccb43186e0b945ed843305e204e436094172012036c5c585ff0afa171c3f2854d0ea121be5a18c3708e62f6c21982f1027221cca0b474d90de0404387cc33075230822b9ce2115b90c567f585cd014335e467680a1013a15a42b9869482032d0c080847318410406080874d25c212e4399888d062a1c3c2b284b10d0e412a387c74d186d0c5644682e302021d3497084b90e6643b43f880cd186e369c2ad85830b0215940bc812501961cd435e84b10c022e2c61088550e1e2b4c71089270f2230b48178313862a0c4c34a470f83261b8405c870f0041223608089cc91173e645f8487181e6001a1c1c20d041e0e0a3a6cb430e9a506c080888109721ccc8768bdb0c2a0bcc4e682e302f2048c438474d8e9a2d0a444c49f08e612e439a86bd0e6643b4267936701420a743f88179024a001a3a6c4ab02021d345ed8f99265619bc2be8c21110211cc25c87390d3e30cc2dd8ad28e9b12ac25881010e9a2f6c99582f30c2a2222088c16105e61854255932b0c7a09949228111021652a40ff853302761f92444cb8b05ba293c441c1af22c2077c368474d8e9a064a440c49f139921fe7108aaa90fb51bc48948778306509a434c6b311e904060c188691842249c2198c350d664ddc2238ad3185a2e2c39a82d507761af46bc90f50136040ca00822d17b606ec09c86c101b6040243ac2f9016a02ac07482b48d570b54115822d037606f4106820f0d5521a60c18c21168621a42398bdb05e204e461b82e51b4e21ce2ff8871a5162e2a434c86910df19bc7cc8bda90db0b649ac486b82122e32434c92718665214112873517162b4c35e8a4f276a4c94616809b099d16ee2b885ba90cf094c11645bb84aa16ea1c0cc7d0af231fa10ac381042921961ff80208fc30b3c132875b262e07fc09d87e1251520c601f803d09664cd20f6c2cb15d107ae16784ab03d64cac30a8533261a07b4368859b061a002441848638afe0f3a41cc4ab10711b46368859a8c57162431548518b66431a137ca9510a2234a0e8c1d104dd21862a4805e86531494194462b85da18aa368c20f0451044e25892f9081e048c20d811284a31674368825081a312ac32f8418815f03440f080ae90bb019c8a2485b82ae39ea42cc6150cc11d4e31e875290af11448ff4101856e04040ff485389564caa428d3771509213e0a68fc0909304640384325864a4be46b482010a521ff2421c20d01311fd63fa859a908312ac90b883984024d0c3fe426d878209b2192c325107120fe8f68838907b0cb40ee8072904316a4858470d82661c320d9c22b045a06bc0d982b703fe2084080483ba28e1ff241cd1390ff909b6307826c8ffb08043fe81fa811f07fc047483189b2071a232c2c308ca4fdc209482d9fd619144a0856d12b51b66a0881590db120ae75381511d0520a68e18827217216b486048278b5216cc85d4825835e4ad488048239f123b1c0a38fc08bb325cc4b0828d12dd119623285d9058520861e085d9262e017a1b0c36106aa3ab223cc92d187a11e4625471b8e360b42229c45322d9207e8ec917c8a1f06f42a3850e90370b548bd451589ca145240ac5f3272120360848c6e901712442664809a7261cb49d1476d89561db2403c47508ee24ba3fec50b0a9d1fe617187f08fef05949c547f5841e08b216dc63d04160b6a3f9d1ed20311fc624f94148fdf04ec09980248fdb345404947e99d221f923f3cb950bca2e323f2c26505351f8630b860f1a151f7e8dd841087a717941e9434da5be140c1a690628fb74bfc8d145db8782176a3ecc01b078640120f5d2a303d6130a3ebc4b304511f4e7e987328f9f10b464e47138866326a25ac2c10b8903f607e8248872b11cc2148311096a1c4c1ca47cd88e211cc63547cb88ee11cc49d47c9886610fc8294287850e175c9d0430789fa0c1c91a47c7893251ac3e2c67725b11c7e24f89e88d2b1a5438f47c388ea12e489092bc8f831af487447bf8ada15bc5754757887a4a1a31fc63f22c50c1e3ab86f6800f0c1c0034697860e1a5a37bc3070ded1c7e183871e8e230c1c3884695860e) (ReplayFast.packedGroup 6 0x9bc25580370ca615f4176818d058a01640c38301088e1cd487782cd059e022411285bc84df040402c8037031a061c1ec82c5088e1ccc137904b0aca301a137c4470e6a43bc35e8089059a09bc47787c116790f66223873521de11cc45383839186281c3af8a04864b01b409e42c5888e1cd487786bd0e66040402c847305d23e648bb8633072e0a9c16282cf0112061c18794231fa605240b68910861f22944694037886600da10ac0eb104e0c3c79b82371e6100de080818d006e0164223873521de233453f875f14f906fe1768859251606ce299930c822725c4454875f12dd019e2f98117037d00de08081870202019c1dd84b100b21a0c01b85770366085419284b10d06197c25584730b66044c4d24325820200dc25880590d06019c0d982150cbe15f42bb83bb095611cc2d980d1022604ec09985bd059e094c3fa853303e208b210ac65f07760bb425582cd0b66158a0d9c21509620164341810105da12ac33685770e8a1024308885300ce00dc192807d05fe03b42dc8003045a06cc1c183d88b7316e429d882917690c9641d80150012212210ac4b100b21a0c08082ed095619b42bb874508121844429806724120c9403e80830da2009410a84e5036e470429d85b88aef040403383bb088e1cd487784b100b21a0c17684ab006e022416685b30c5e197c2b1c0d1081e1d6c420807d01da4d248a191450006006c2bb827d0586422c2b182168eb70b3417688830276216413281df0b361584922874d82ce50bc001462f820212c402c868305da111c39a90ef0112019c25588530cda1844317840924121d6c192c3250e991d6e42984470e6a1af403e86d104dd1d3641d80ef002643ec6c091168c5f18bc82045b3907e01f481487070985089623982e31412111c39c869f0e6a1af43a685bb0b66089455646d184a64c92317c85321622cec2d490ae8b7b111c39c869f0e6a1af42fb85bb12ed06ce94e822b036206ca2dcc4470e721a7c39a86bd0b7217dc31785bd04aa25e2317c56d0ae2262a2dcc4470e721a7c39a86bd08e60b8c504874d0b6616e411c85bc8b6715b42b88acc84df23bc7108a9a811323b4594875f164d019e02c80670aae12c422284470e6a43bc856904104de16cc29e862f2326299a033c1010962111402c868305da019c167904101121b442fc90b30e8a197c31390b48e8b410425588530cda42c444a82371ad24062368c1af0e8a1b449a58d7c8e8b2254074822a81130864258844504ae1bac8ad8089023a23b47c481091641022610c81af0fda41c2033c1010962111402c8683006e019c3a28089215d1d1622282ed095638641c980e901da004c44a88390e8a495c28640678962111c39a86bd00cd02567108a9880cf1114857839320e2026c5a985710eb501662198101012a19f4033805911120e944b0867d11462fbc1cb8b9e914719f423988a292c32cbc1cb8b1a923f159482548919302388445b488982020254033867d14ba12c422290b6907b414ca209026812b10cc04a474d8b32388456544ffa76a263a089c2e302250f364918e21159d089629e9379047216e204ac06700b2040423983cd012a061c0d0822504a3111c399878121da267c59d93b71bd61e345934225844a0ba441e4225888e1ccc41e8225132d0686146874c812b019c02c810104a206341e68095276a2caa04acc9708e6253404a809b088e1cd435e816b020613fc5dc4095812a0682128c3cd088e1cd435e859d08e612c422290b721620bf40c68187192e094404d88891121234e4c68e211185229e4538991072e263a453c28d138a0e5c4d948a588e6127425c87350d7a17dc14689750f4222b22fbc9891c4222fa2a0cb7713462aa447f849f0f41019e080818d020211cc02c8067030e226433e87f90a82127421984b70e6a1af42fb88a385ca007480445418cfa0b4c52e8a45106e10cc22c85c50b9215f488585410a8e40242d085fb05c24d8c98b4899875211cc0808c9716ca27b421982e5283a300ca0b81230bfe223e1868bb4911b06344a4475b91b2133c550406780b20404033875b086604040c6818700b211cc22390b70e661cd421c87810d7a1fe400e900925920a7417288ad26ce266240ccb3f072e2caa3fccc07072e2ee23adc43305a6061c3ad874d98060ba43a6475b88e645dc41e474d9132300a2fbc8f51c422a7a128c67d111a111c3998095132e2da4112cfd304ca2c7a04ac57f129a089404a41a1888e1ce434f8473051a16ec04acaff17724c945404067886601643a681010cfa167419c82d30c761d6c21c8e192162063417e904104a203ac0748ec71e2205340a981a11f823e2480c8067228633c404a828a84a3111c39a86bd0e66167412885f7112a20623adc059020219f43a6888d05d2111c39a86bd0e6643b433e8473031a22643ad80c90ff2265c686888f0fe11fe614687f913e122662238733192e27b47e9826517692256858904104723d3240cc99f16ee3f4c1328b268eb7111c39a86bd08e61d6c077809b11122062448cb6d099e23fa444c28d190a133c4a6475b88e6021c3ad881996be265c47a881911111d6e1468a808bef11cc85890411e9a16b411c90ad0eb60ce41b380ed211e17dc788488f853a23fc9b38b6c911b11cc601883d96660a346034827a08e407c11a8f5284a3111c39a86bd08e6)) (q (ReplayFast.packedGroup 6 0x43bc6bc816d1fd633b404e8389020604142ee85df0ad21c6437883b9112608241318acf05ce1bca142c2cf050a1ccc39a910f0b7616f602188ae8b77082c17593f1008624422dcc433088e100c1d489ec850b11cc25b8447093a0a122d9c185128115de0c389f08ac71af400c43c988ee11bca13862512810b463ea857883430b44080d1230031016616487aa806f00dc5aa81a1006e04041e48101006e068402c8187006e276a02cc2e318d210cca0e8bf10246185402c41a1834200dc0808b550ac611dc0c689368ac70b9463285338afe21ba287c3c90866279424f8bfb096e1cd428783a5072e2eb2287cbad059a06341328de71281116e166818d04ca379c45a43c988de0f2423b82a2874b19f433b8c7e8343068401b810118ce19f412dc3a517e1068601b8b550342040401b825a879306343129426874b0e5c5d042a3831a250212dcc690cee222a0d0c101030e040401b89db05ca11d42199417283a2fc42ff812300b30c345d040378342016412d80370752040464a86b31119096e0d080590202096c5b3818d10d1096e12d810103420164219845b08e61acc95e877d0e2a12dc24f818704df063445b425b820200dc02c818708e6096c1d241a1806e0ea41378b6504de00dc02c810103422d9c1518a9e83430404137803700b22d9c24e8473086612dc39a87d1034109be137803702020f24287447d8752281423e895a8a1f0ea42398c970a1e061c4f6450f8866508c0918c030c2a223a1e4c26f0cae00dc0808187113109be01b8059020211cc13783c908b7326460284518cee3e621e4c187074b27bc2198c052846505c3c68bb684df06340c3825b074a10cc1378980874b096c151c187031a10cc142c3a504de22dc4f889d9095637149bb862b13ce143c4d5426f88e6127c25b87350fa22534347890684b70634219849d08e612dc39a87d1030e11cc24e84b70e6a096c14288ae84b7505c2ff9423024624641868906812b12744f84037820206342198037012a01640808187088e1cd487788b713da1d7c4f74251936a0f2489d89b2837f2de495e8aa8806f10cc01b8473093e12e439a90ef012a016408081bf031a07ae59e8b3b0ebe23ba0dfc10100b2025401b81eb08e6127c25c873521de09440c6861510a60404044875b037d094630a830d031a02220f5c49f09621a0c112818d072e09420d0c18d11e900de21980368103301495e8ac2806f025401b8059020202040c681eb059a11cc24f84b90e6a43bc60292bd03422b0a0f5c10100b200dc04a808116fd06863e089188103068424f847309721ccc87682e302f2048c3f888530c2a15f4186825b1562185442980c905da0b3c14b82950a6607ac13587f50102094a12dc7390d3e1cd487792bd0b7632520d0c17509621a0c0d040958866040402c8037031a061c2238735012a0a144d540958866096c24f8095044a063433b8f9908b5089623984b90e6a2de43e18aa9059e0634112409584b615dc239849f09721ccc3c08deb0bfe43b49db81231a1a0324173825b0e6a0c340c686bd11da2ca46bc809528021eb404d804d01dd096e12d849f08e612e439990ed05c621d212dc25b095619dc3a88dc484b7096c239826f08a216f2137c18d093e12e43998735177209bc1cb425b893e11cc25c873321da0b8c0bc81230fe21e041ec8deb25920ba42ff823b031a0c34151425188e6127c25c873521de05d41288b290ebe23b207acc95257a2bea01bc43304b6040401b805901ea16e40c3818d1322116e22d82cd167a158c9b6881888b7173c22d85b28b9f06344768beb0129116e22d8b3e8b7303d412d8101006e01642dc8b7f059a4db42dec3d90ff103d6223873521de1af412d8101006e168c02c847307de0e5c0c685bd0b6623b40af849f1c422ca467690f51af23fac31b838907221bd407a90348b7b061c1cb89ab1f321fe4223891f0e65096e219825a8b67061c4c7425b8202016401b825b0b6616e60c389bc8b6719dc2288b3f08a215de59e818d0ac7111c39990ed276e3434029847305ce40246d7851b0e6a43bc35e812510220c54477445b831a111c39990ed276e3434029847305ce40246d7851b0e6a43bc35e88ed101e049418a8b2888a3111c39a867707b2063417f8b87183a248c35e87c107990f6623982e30fe2033422394230e6a43bc35e94172012146c602812510961804050818d1231096e2198101031a111c39a810100b2096c1ec8285859a0a121ecc18713550f2616588ae84b7096c22387350e66040401b867700b211cc1378bb9088e1ccc39a826f05c61fc43c082e9259208ec15142c5a57a2ac2151c63902be1c543998fd304c20a8c5db82cb120d09be1748677059a09ba142c6bd030e22444f787c1116d09be1328fd3129a379c64c425b8202061c01b867700b209bc0c6828481eb096c1e485cf01ea1bbc3744285888e1cd402c810107b20a1416243d9888e1cd411282cd16550a1624f84470e6a1af4399878102020ba402c84b105ce37ac7e986f90bfe09941428ce911da105497c844508b6114459494890dae43d2137c18d088e1cd413782c5915a263c42289a084df111c39a873305d219dc17f822505ce3f4c37c82b704d609940ee88ed10ce025622387350d7a0252112d0ef16f223fc95e8aa90f822caa0d0c47303421fe201bc4330202) (ReplayFast.packedGroup 6 0x22b4287c427091f1814a0b41d585ce334449588f90866505ca1185ff02460c3448440a1806e51ac23980a103aa281c21989d7096e0b3c4db845b8f821cd20eac03728d6028423981d5086612dc39a87d1194a2de4112c2e319a1075601b946b014211cc25c873321da0754623940316990756239946b09721cd4167822505c633445e487c11949028623980a10f121ccc39a8781021a4cf44d09461131d04364fe9461135d028623982e719a20434219886f096e36bca0e851b0e6a17fc3008123024a04a435e90ef0fa202841868c44821b11cc1738cd10972369c2ad87330e6a17fc28d90ed0d7a43bc9db8123024a04a430080a1061a217c18a8c4481432f1c41a80a081530844154848f02e618bc06e810c806f116c0c181d5001e272c5ec81d5001e143c56886f9184e0f24614843308b600dc38784470e664dfc61580a917111be60ea800f17b200dc0ea800f08b61db4615937f0e66100c61486f91711143e22d8cdd006d06864928c2b15a2308c24e81a088b700dc00781d508b6037c3608bd88097012c03d445ba4a607560c381d48793100c890857883ab063422d800f17e20754219800f0792276c24f84b70e6a00dc28787b9126e010c1cb86bd07921f0c3398af3058e00640b6825b18dd1f0e0218397059a1af425886830f86214c25694770d1a04ec04d800324891ee648290ef175a51f45d586fb29562aba287cc7d127a2ea4a3e82cd04ca379c63d428592fe0064163828488b700dc00789db031a2fc4219849d126e11dc3ea428582da277412dc1030be2224a0eac18d030e003c0ea8037050a143a0eac1d5001e096a0eac1870cfa00dc2d1800f08b6509c4dd87b915822fe411981d508051ee61059427093a0bac9f887b888b719f4a13849d0fda116c3c447ed935219f4a13849d0fd710cc3eac7b3096d075642381d48f872bc4470881d155d116e39a873326fe116c4f147ad8ebe2e523adc3b5089d1d460da82028e9b021c077400f801e00dc0c3874581be1b045ed40a9892a0b7c0b082f7095618f430a8853248a164c10882430fb21f9409d80a910c913c63c090ed276e13c409193228e730bbc8d646d7a5760082007c00f0dae273237cc2df092a0bbc0b082650c6647f4266826505de185c14946f581b2037401246f181ba076412646ef8dde036406e845e8ddf093497a81d908bd1b5e0078bdb001e127c1dc80370e664dfc61b8615149e074c5c546338c76058416f82ef04ca0b0c10891fd03c6078412e83ff255518be177824d25ea0784086457383c20932226c3a929090f362b98930801f0634007428b9c422aea104c7350d7a0f32007c209006e18cc00788b70516113431789ef18060ea4a4287350d7a314c469462f851618bc6298043136d18be14589c7089b059c4f7947d140a234c1d4844c851712742398167086612dc39a86bd1c422602109ca030f42262a0b3c0431355003e3198209006e003c0b38213051651f44a6428b893e0bac4ae89591f3237ec39990ed0f6e2352109c92118a6248a0b3c00f006e1b5c399937f1231003e24f8633041200dc23986ef0c5e003c0b38433096e1cd435e8c530799059e24f8acd0f42306a007c49f08e60a2c31d82d328fa10cc25b87350d7a38841688265001e14340b3942f000604ec93d400f84ca51f410882131436378c0e9813b0266185c00780248517127c2398433096e1cd435e8e21162a2aec31e8853095a2164166826500da090c3a6828a8c5f00dc37886f518a618ba37ac0370de2010c5c246f180862edca3e8bb88ddf0bac36b87330e6a43b43c093f10d7a4edc6f5820b1c42048c2ff8ab1061a2b0a36bc49f077118ce10486330dae2304169867d22ee22c236bc633006e0a1410486d712ba0b4c33e917712451b5e24f8633041211cc3c4803705d61ccc9f882a90dae1b4449046d78f6600da319c037050a082431989f1093a11f41dc87350d7a3884329898b0cfa0e5c4bc46539c4225da23ec47d0086269223ec47d008626d2319c037050a082424f86330ca60ee439a86bd079a1a7e71082d10f262c52329c03704120a14319849f05d61a7c9f88653055211cc3c487350d7a388456686d18cfa4f2a34fc49f08e61ee2329d37f006d18ce24f82eb04160ee439993f10b9f173c317c043170d173e23e804317a911f600b80e90d410ee6239878885a3388455e4209806e08241dc843308fa16e42e788bf11560ea416845cf8c7a0bac201873521de4af447488dd11b615b47cc885304ca0b3435393968b7310cc359856913120ea43ea875e8ad30b2c359849f08062ba439a8ab9108a2b2a23ec2cf0b721cd488785bd0b720b3c39a910f0086127c2dc873321da0bac48083010f6e231a1dcc4b10c860824341803704660fbc21983b90e661cd435e90ef08fa4af42b48263115515a66bc875f013a3e5223ec2cf221e16ec457839711610ee623984b7088e127423e4209806e0824142c4ab0f89082601b83ef08660a14104426388061ccc39a90ef257a098c4754389886611cc359809d131a25dc24e944f096d02763598403013a1ccc39a8abd0fd643b43c086bd21de4edc9648deb0252049428d8314841310cc23982330412253424e84b70e661cd487792bd1156098e9bf88dc84131acc5588981013b4ddc16586b302ba10cc31b8473093e100c39987350d7a))) (q (q (ReplayFast.packedGroup 6 0xf34169816705a2234c668829d26ce05b423e8b0482cf11cc21284b70e6643b400b874f02cd0e0e5e9804316250c3e239946b0742109425b87350d7a0f641d483830a820894187438388e651ac1d08425096e1cd487783d90ebe1af471082cf0706268c59583cd19a20a749b3816d16da11f608185f125550e0e167847307b20ea4a358425096e1cd48778225136e0e0c132847d0802176471f917b0be245f223ec26505d220cc14a85370c3217a471f85d887b328141128b76874351ac23989ff1946255c6fd87a10e6a2c24877875f182e2f2465282e9008609945ba82e3086650740918833052a14dc30c85e91c7e2a32178c09d006e12c41d0819307b22f6c49382f108e6127421284b70e6a1af439987811c4211f406f848f15a513fe5c98ad905aa005c8878c4a88fb11cc61983a9051a2d0a1ecc49d08e6310c49583a91bf60a343d08735168e2b5c87780df0ebe311400b8bde8743061c1d08473037e22dc239849d084a12dc39a86bd037e38841ec816713010f66239849d084a12dc39a90ef037e1ccc3c086bd07b21d7c1d4828d134213fc2508cf513310f6635e85f71366010c99e899e8743061c24e84730742254c45d83a91bf60a3439988f926fe24721d0c187093a0f6421983a087b3061c24e83d908fa37ec3d087b3130a010c4d7447d830e127423987eb13f50f6624e847307b20ea46fd828d0e66266c87691730f6a4eda1ecc47313f62dc42199423282e048c2ff830d17890f365ea8b7900862c521d0c9c108e612dc399878105ce28249648c13123a03242be83a9051a1e8459b91bf158d0e2660a8c1303da247218ac75f138d098e61a92bd15a5033603f80ee813b02740c18473006e0274066818d25de10cc25b873521de1ccc876816104c6337418a89d715ba334472992bd05c22f9c0648c4f092a0b7c5cb82650c6647f4126858f09990c562398433096e1cd487787330f0205840df897b1372112c95e857d13aa18ec16f83150e7218cc108824d01ba193a18ac473037e269a131c47325de12dc3998c4713a24dfc5ef40cd813a060c239803704c64bbc21984b70e661e040668c2f037e4cf44c94263831a0272050d2bd156902760508473006e027413192ef086624c44958315096e037c39989130f02112c2be92dd1191098e0c384730712255c46183cd04c60e844ae43cd884616ec3994389a8d611cc1c483cd084a06fc25b88ab0e6a43bc95e83a111810f3645d826312aa247433e839712110e262398945037e16f204ec0a108e600dc04e816305ea037c1c492ef086612dc39a86bd07b20f345cb820b08fa45021ecc47325de10cc25b87350d7a3884399878101be0bd40b183d9091e21f4225857d25ba2832247d1410afa112a23ed0dd05aa495416043d9971e2b5c86e82d5041645045ef863f05810e260c3809d814212c40c9809d0a3a0e241d087350d7a38841ec82d1162a211410443d9859e443c2e743898a3a1cd435e8e2108e606fc1c489790ca6099416683971bce19f44c54389859e443c23e409d806e51ac1198473013a10cc25b8c1717921cd41328043059a1af41c4869e813b00dc04e83a185a61b4204ed46b046611cc1d08433096e1cd435e8e21130a027458343a185d651ac239820b074210cc25b873327e227021d0c2cf28d6010c1dc87330e6a453c88789b4862b24c449588b3037f0b9c66840cd93ae2d341128c46814311cc01b80a1086603340c38931091e24aa066c62f086651ac25b87330f022514653933d115902860508473006e0574066818725de10cc25b87330e6a1e0435e8725037e2e5c62393b518820edc0849367099e0f4414f83870e3106fe0c386f9267a128458c829d276a4d9c5a240cd88e651ac0668433096e1ccc0df8b3f182e08942bb89d6837f1e041ec84b117be2cdc4e083151701033623984b1086606fc06683a1169a08944eb43a188e619f41cb8577044a2caa066c0cd188d06fea358433096e1ccc3c081bf194e181499e83a10f26263a18aca310aca19f43e441bf8962064c066c67d14ba0e5c21f8bbb023a3442050c473006e028406681bf08661c3c3ea41bfa8d610cc25b87330f02248c477933d1239033601b80a108e606fc06684330e1e0c5421187350d7a061c43e41bf88e606fc21987b90e1f127425b87330f021c3c99e818716591c3e0c38bde837f11cca3581bf086612dc59f8735182e08944db9461140d06fe2398433096e1ccc39a8781037e0f6665381d5a67a26420dfcbdf166e30544e087d107b102862398037014206fc3e181d4891f123c47841bf88e603340df831508461cd435e818707990c5665286b3161106fe2198473093a12dc39987350f021af471081bf267a2a9c54c8845153906fe0c38ad6819b11cca3580cd086612dc399873521da1af487788d31c4206fca018b08819b11cc21984b70e661cd43c086bd21de38840668ca7267a25d2066ce21086611cc4c28b0715461ffc1738a09283a37ac06681250c060c52050c473006e028438787c38f861f560c389308f87127421984b70e661e040c3892b267a23c2387c4730e1e1ee60c38c47189e108c39a9461172d1c3e239849d086612dc39a870f05ca061c5a5946116311c3e24e8433096e1ccc3c084a10df3061c61740a188e600dc05081d583aa18be4ab88ff044a230a0eac1d51176) (ReplayFast.packedGroup 6 0x181c1bc829f072a1d020f5c265271104b621984b10b460c8433786510e46138c26b858d087e09c486b814103d619647e7812d1079084e01b8081185d07b604092528227020400b803701ea274456b8c45093e4af43be8715077102060c3809d0042005c1288263031a0202050c2ed0f6e4f2a040c09d050211cc212849b096e1cd48778081022616e4109408188e6109424d84b70e6a43bc050808108e6109424d84b70e6a43bc35e873321da0bb41cb87b703da388495e894a83db11cc668829d093607b45748a1883db23a42b48b10814311cc668829d044a109424d84b70e6a1af405081ed15d2388455342818d1e0272128c021002e027412882638ce6339a128c09d006e0634347871f05e21cd435e90ef04a2098c71092bd12a9098e4728569160d094645d8e211309008601081e7831a2e2a07ac4730936109425b873521de098a050c4730936109425b873521de03d2010c01708e600dc0108187171e126c21284b70e6a1af443f8902804312c40c98017006e02740108c530141044e45592bd11810286239849b084a12dc39a90ef0d7a0b14145894a8043314c38f83b90e6a1af487780a10516255200bc01703ce00845ed40898c7a0bdc988820b05aa28fc95080d90c5a094c2e58496804306340c38043013a314c0108473084a126c25b873521de044c04489c5062a22c2089c251013900860c3809d006e0944629802113f622ec08989fc84a30b549b641e7802e079c5bd41eb965a08944dc41e7802e07ac0c68281013a314c04e8187006e0944239849b084a12dc39a86bd03ce334414e911d013605bc2cc8ae912410a0601b8b8084a3082c16782ed0c7a164433b889708c2199c14382da83d7063400b809d18a600dc04e8bff17d602240c381e788e6109424d84b70e6a43bc128408988e6109424d84b70e6a43bc11281ea8043127c1c44017813a18f4258801704ca008402190f90cfe05840c94021802e11cc01b8089050230bc24d8425096e1cd439284730172060c8e8847903ce0084081841f0bba1b820f3c0b9013a08ac17982d504ca058498b80b924220c148e883830c7a0b0c10681bb2516458498681e709c617d427542818112005c01b8c2f08e6109424d84b70e6a1c9435e873304ca0b5404e82f30c7a0f341ec81632306113498b820d05020e84528820911910e8613282f307410a0613285f101ae0a021ecc09d079a11cc212849b096e1cd439286bd0e660f6410493b508f3273c1128b44879b123c2398425093612dc39a90ef0d7a1ccc13282d50c7a0f348c1844d041a139c23c84ff125e15b49aa864489ff1c9435e8209098e30fa273c26501ae09e2263d0ef0d7a49ba1e6c473079a0f643af8b49044a274a247c48f064219bc9ad879d14dd123e2398425093612dc39a87250e66099416a9253089a09ec13c848f0bba040c263841f125111360d7844c898f1c9435e8209280230fa247c63d05aa460c10682f304ca058c98b80d7050217ac2f984e7060a16348e940d7822e043c19b80d71ab9113631e82d523060834179826502c64c5c0de81bb060a0cdc8e987e91ab90f66478822511650f365a5822513a90e8671f825d0c26077c8b0411387521d7c3be87152909043616a881c8113063400b808908e6109424d84b70e6a43bc132809d18a61a3c0c3810d022622fc460856d0c8a4c54454411388e6109424d84b70e6a43bc35e826505aa044c0d78279020634a4115410d88e6109424d84b70e6a3344112829d021a07b647e8ae911f5043635e826505aa1f040b6810304f206bc5134089802e027401b818d18a61a3c0c380890772127c1d0408988e600dc39a90ef011210cc0f69423021a22ea0f6c0370e6a43bc1328473029207b44a98955119e15b43de8e3e83db1af416a87c102d62a2c04d932481132dc447c875f16e5005e0448cdd0112027401b81ed171e11cc212849b096e1cd439990ed002e032406f8e53134d005e877820b0432005c51f89030f5a13fa0f6c089013a00dc0f68187013a314c2398425093612dc39a90ef0e6643b410582cf26da0bcc1288e530192092488e81e104a618b413582da83db07b40c3871e83db0b3c9b68bc503da314c5e34089806e02240c6847307b2060c1e643d9831a30ba044c3d91716061c239849b084a12dc39a90ef013a314c167847326da0224112825087b300dc5d843cd934e089458c420982ba0edc9b384cf021208221d0c44d13f507b60f68908870f09940d78279270e38fa1c1c0b9035e4404259820d07fe01f40ee92ae861f1a4c38842f19bf63222168c63b098d0a7e04d83870dad0a362ff81d284130f4414f8cd682cf0c34330840100da472c9cc409d82ce060c0b3809d0412063401b92ef13ae3134623847319a20a745748c4f09621a2495f420982ce00dc104828d030611cc5ef81bf13710a361048167013a00dc0c1847305a20a340df89cc851b0ea424e847313a20b9c8b98dfb051a1fc42ad85ff0e662d1c064857d21da4edc09193e714a50b464e981bf188508260c68167813a00dc17881671262311c626851d07521cd48778b970ebe313c01b8c47084a12c43448723087e42da0b3c037129a11cc0c3946b0742109425b816705a22e1c021820885a3061c23983a1167e08944e4416788e651ac1d08425096e1cd435e8e2121de0c3c11983830ebe)) (q (ReplayFast.packedGroup 6 0x510c2a893570a5219820c2c185030e30c20c2caf913d630046188bb3030a06343cf86bd128e00649da8c80830b06146494251994e2a220c2cc5317c206141288c308273124409c93c2830b2e0c0c28b90862b0df424887a31ab90bc616c839882730b6417b85ef02710b6e91d879a850312449e1918b101617bc2ca853e827317a409c831722c216940f1825c828b128c643413989221e542d28304817f19bc05f813881430c8433780a105020512169c7af09e106f616e820b0452441c17b863d262206f419385950b260f7c22c84cc83670bcc8b0928b036619b20cdc4e50f3106660cc819b0de50b161db83d2854712940af86390eb637fa14fc2f31b9e19ac30686130b1221842e4429b835e4404412872d09650a361828dce84c7098c197428b841e0972040c61501010a2616e85090ca90a1683990ad06ae3b22131c4fb0a6247b4126425b86ea14ac1b6423f835e077c95781fd01da14a40f8910083430024072410da06a3bfc1c6904a815f048c21b403585120cca010cd930042187a00fc1a1002f043400b8263003d005e01a801717b2063400b803517b2061c01b8017003e00d45f98141015e509c211873521de1af45fc89bb122e33b41128d791662026c88e8ac10792087c5fb86771f59043601a801716f902be09589ba814319bc190865109ae043201ac03503410206179866d047e0a6a01ac18d003e005c01b80a1015e096c01a8925050a147439a86bd006a02045688019276a308a040c03502c60bcc0408a4c850b309401ac63d05b2460c33980351b261584140c86d0609096e05080171712007c00b8037096219cc3ba8433087e04747c8890502122e8a057c0a1096202bc0c9801f04a319cc1cb40af802e02bc482418585a619cc8bb410d8b1a09c2057c017171211dc050801f002e00dc5d284230e6a1af44d48cd1053a4d9c3ba8ba2814306840c39427006e005c00f80af08461cd4877810d04ca0614050893f116a15e411288e1008623ca050c265059a108c39a873321da126c00f80171bce278c1128b5b014229d20c2c2cd284e108c39a81851bce24f445a867727960894479418598f6278c33b93cb044a2d6a086d427006e005c00f80af08461cd487786bd0e6643b44d48cd1044a394c14e8b1d019232b45d4810d02de2eac04d8579223a2aba086c017120902be639893b015e061c4ef40af974a0b341328de70e6a100a00fc017021a30ac00b810d17f600dc00b810d003e02bc4f285b3021a005c01b801f18ea11dc28e87350d7a1c945d68265276a31bc4068019083e2bcc2ee8e3f14ed02be63a82a308ee14746688735053a1af49b3816d18de096c5d6401f806e005c0868c75003e31fc23a84230e6a1af4877838115e602bc4f28185128220b487a85dd0206224c5d640af859e11d42118735084a04ac11292e316ba0324887865d015e2502086c10d0343005c610410d830e005c01b810d17e6005c65389ba821b0634086801f002e0684128828108ee0a2a140c281037e108c39987350f021af418589a9132a010c142425193c224f4109c477037d068600b80370f96084a086c10d10ee04340c18037002e007c086825108461ccc3c08735034230a45ec90ef02c6309c1858579124a2e245a08ad104ca43e416a8001098d06860c3810d802e043423a8c66821b005c08681a1037e0a320d0c017006e30940c6810da84e007c00b81a1050206fc21189e113c61cd487789a90df626ec086897e8343509c00b8037127631cc4ef8c71059630940d0881703d7127435d86bd0d8a1e0439a877f25924f5425c41a1859621e40f4857f0f7e4f645ab401f802e0a7c00f8183003e0b140d08037002e07ac0c68ca7139507ae3e68bf303d62e92162c017034211d4224801f058a060c4f142c5806e005c639842502560b9c30283fc8343005c0d0829f9856063400f41a1803e005c01b81a1037e060c146c18d139506860c68c24803f005c00f8477284e24e44928a311209007e00b801f051a0a7c16282d90c76108c39987350f021af40c38c2b124a2f64250933d04ca0a745a0867f02da11f40d042c58962108c3998781030e30ac343801d08950a861088024853f061c5c4428d803e005c01b8251830e309200fc251002e007c23b89410517329c45a401f8516094400b801f051a19f41cb829e8517094400b9427051a0a2c14fcbfb037e26ea145c017284e007c140828b072d0a3661581bf13950a2e13284230e6a12c434382cd1bce0e940df89e2850325040df88b4803f108c39990ed1352007c5d64251806e005c63a87cb184a00dc00b821393be0b9c2198daf283a2fcc3c68ba48413010479c41ed90e6249a010cf2d0b124c7c6c982f902c618f42e885d7106e0b0c10b91e9004104b61888f7c82274d4418240f5895e037c2c8825f1aba093496e8fd681030b74040409d85f203f46ae408184ca4c5c1d04021a3f6357200bc017006e0084040809d185e060c239849b084a12dc39a86bd01ea388449340f581ea11cc24d8425096e1cd439286bd0e66237c10493b515a902760408bdb006e11cc04e80210102044c0f68495042604b42198017139a07ac569812b04a211cc24d84b70e661ca46168ca9051a293a128c47319a20a8424d84b70e6643b472982250256057c39a87250e5211e45a483b7195213bc1d48571089e) (q (ReplayFast.packedGroup 6 0x9be04a84b70e6a43bc35e947b0bba22dc3dd89bc822300dc0c682f9094604444c48a03117e02f414d896e83d310cc0f4411185f2128c1378037097227bc40484330222111c39a82cd0f8243bc7f585dd0d7a43d4081889312f112e617c84a304de00dc4f79377130602f414d896a89470be44f6818d006e22dc24089ef0af22024219877d0222502a240c9ef26ee279a17cc9ed05f21202250c47710c5120601b84910c4a063421988b708ee218c4c6828b12e50be601b84910c4a06344f693b5012a10cc45b8477058e218c25b8cbd13f107a65018863140d03de2bf89ec817f15e44b840b98f5627d200ec01f003a30ba040c2070c6e0b8c24f815f096e50746d7900903d21ccc30186010b0215d4379871101ee1a4a02cc47708e2250a00ec48101720164040801d00420be200ecc2d09621a1c24f843309e61ccc3c08c37003a4b22040c49f074a30b421984f30e6a1af4a52892723e600645694059890202e400b80bf00b229848f98807086612ac171849f096e507439987350246249c61a8ad30dce1af48778ced040e2f6c690808080b302fc8f9849f186a30b402c8ad2890300844e6445b85b21882227c47508ee2302214c5a10a4e17221efc2c911021eaa1e6c47708e222e21e2c4750c910eae455857911810c2e23a847113ed032e530819280a711dc171849f283a282425b805301961cd487786fb0901020613280808173008400b80b924a504461d589d881730c2c61783c505ae00dc44d80b923a250fc1ef82d7186e04445ed43c585ae00dc44d80b907890c2e4e68c2f061630cc61a83c915a50c2e2198c330f22127c185873309e630b2185c2e3093e43b43c08179061630dc091878f17b50f169928690862b10a423a85790756481a184c45b096d0406a40801e802f2c7c0108b43020210cc00b9481031a0b34347830908ee0c5424f84b70e661cd487687810d7a43bc1e282e904ca379c7e98b78878b2cfc59e88111a1a4edc9648deb1af243d47f58ced011604a4092855d0c02180c01785e30d290c5623b8433059a26844d1849d096e1e9c4c84309915a23bc47e88ff05d209943e98402820300845a184b1132e0c240808683072e127c219818d11de0f3423b84b7167a0f1439a4101893e10cc00b818d02021d8c11885fd05164d8c1588b33062a11dc25b87331fa628a2080c18d276a04021e6c49f086623bc23b84b71536204459f8735058e0b9c35e816d02de50745048105020e001a080c49f086604041748265062a11dc25b87330e6a3f4c35e8aa900322db218ac49f11ee23fc3e984f28203127c21988ef08ee12dc54d810116690c2600b8997031a0b3418a83cd08061cd418480bd0f824c9446243c5831a0b343e088ee8613100c39a82cd061209941e243cd802e0c545b343c59bce23ec1e488d8862b0b343114309967a2a6c1e48b3a834f069c41942f994c2494a16dc2d9024100860c38b43030e00845c540db82a605347b540a19d1a05247404021814200840c3801f017a4c941e68a3a8043007c250802105b60ee406d837c85b712bc16d8187061209940c182f90c7a058c23c82d90922491422783c50629008606d801f00420ee41be40218042061c0c184788943061c5ed448f89161af487790f51af23fac081809b0bba4eba23ec46318a911e661a892726ee30b2239c1b7285511a631a85e51235118625884450866414a050c0a1030e060c493445986162522227c4692705113600c8b1488431af46bc90f50136040c9d843d98136040c2ee93b0814310841ec849d003e124416c863b08ee061c1d28433096e1ccc39a87810d7a30b45ed933d23e600640508af6885b0b942998afa88430f642588421030e1a1c1728477003a21ba210c3d908ee061c1efc2e50a6630ca1ecc187186d0f5657e842d08620f5457a4307893a11dc25b873521de402431c815d059607a432383af060d0f564048ae0864319bc6c9849109be0c842e885fb0dbe17221e9c59b0a62103a1d2c2d90749036e06d93c6879b113411543c5825e0f121dcc12f24110ede08b87708753484402f43a58be24e021d0c6770b2236f21cfc39f06c30e841b0828487430d3c1ad835d1d610e7e76a8ec6870701bc09f41a1801606820ddc08500fe00920c2c18523e606ea11fd0a1209e43447ac83b1216106ee0dd8187047d0676a06819d1ec6053c73a423f847e2952168c0b523b508fe0c281bb17662f840c1839e8377061411f81bb1766291c145c18d05ba06bc99287d7016a0b44133828a85a34c940d78e3f24e617a42f7820f00be03b49a992ae85174ed408d42518a5e017a11fcbe103772ecc0c2838318a608fc4b68bb3030a0b74168818d047e09949da828b0bde177431d88d1074206ec9588a7108fe0ba45498a830f3e10bc08482510d7a1c941ea870d099e0e4435387e087430ba41d086bb1fa62a4a1d0c1850456026c2678a828517099444993bd22fa046c419830d002a496a11fc265047e49cc1458e3e873f49cc10782b1276a4c940d780b510364ad48be825d03be4d321c1c193176606141c18a548733002408c4097812e11b21cac4270e250c0e02f830327f902868c186c101d2037c1cf40218cde028416c8f2d017e1634010438985ce181421043218cde0c84310818b054a163433385290b810e0606c92f486fb02cc1ce433384ca) (ReplayFast.packedGroup 6 0x1b34224847508ee1e1c1fe85ff01720ba41328037061a19849558279080201b4000813f0036059424b80910be229844a5409184ca11c423b82cd01221cec0c6933d12a10246237894f018a024205cc0b107de0504112847708ea02e49da818d124102e6112847108ea04ac21283ef096210fc7e78c0d0ce6329c60740b1803e0b3405c82312902075413280b122be1a3c08a40b183aa099400f8231290202e416683ef0d1e02c408ac44f084605cc39a8de70a1e230a058c68f04ca0b340b091d1022a03048e280b124ba00042869257042e1384911830d0cc219942e141d5803e08c4a4080b90d1e0634227842302e61ccc39a848f0f0207544614231851608c405c84b1276a0a463418396851708c421289c50516271c23a886313910a2e9da80b8846302e4118847508460a2c13282cd0e6a379c00f80cb21de0a4400f915f04ca0b3439a8de7116d0a46530826e85170a2c00f80bd22be22c414d8962851725e423a84230e6a43bc2bc89c4846302e406582ed003e0b341f789c704ca08c405e929d262e0a2c3d8925d035e25c2145c6130c1a0ea2118c0cb13162984460844f0a3a07a639a86bd279a51da065c6730e4502e600f84250172520418584230e661cd43c08725019605cc24d933d05ca27e43d582c50592040c062898c82e7143c50340cb8d1e02e616680b9019609940b9847508461cd46f3818d046105ce05c801f031a0f34211823103d21ccc39a87810d7a1c9499e89f900324d843c5898c819726fc20e87330f0207544e440b9803e1094166849b019611d421187350e4a43bc05c817304ca379c145818d11720e1c454428b84ca190c4c188ab058a05842498103012249120b9c18d137e527445840b98af20b2405c40cb803e0b344de873b061627dc21187350e4a032c1c3897081970c2c21187350d7a27dc4c58019031a2302048c173261613a4048401d803a003c00b80210195056e16b889a8197056c00f80cb044a201c530943e8197007c4ea91f3003e12c44bd80cb0592126c3d589ce82b7007c16c8621270217c40ad82e3044a370423886cd18821e1c99e415b939e275c238850e803b003c00b802102b600741458807044a108c4ea88b30e6a0b2c35e90ef02da05bc32381030136177492189648517109400f869b018a50fc0818225084627544e787350e4a0b120adc00f002e008400e925302b6007c530943f0449056e00f815b14c20c2a0adc4230e6a43bc4e9897b0af2275200ec0210962064c00e84b1092a0bc200ec021096200740c9408192f6273c00c88b2803b00840078017139a007400f82d908660bcc44d803785c60fbc112812b08920ff42ff928b28c6458200ec021001e0b6400b801f07de05042588a61113602ec219843f02060b8c24d8225025637042248eed0d9643b41fe86b90e561ccc0ad83fb088e00a41a38d00801f003c0108017003a00dc347946b02020a2c00f818d01010a2e0c68101040f0f144fe88bb003e1c6c10340818b460e14040420793e610cc247876a806f005c010801d001e081c14589e9006e32840c68953086611d424f82cd061100de14589e9006e10cc645888500a50a2e0c6801f1a661d8c21984f700b20a2c1e78ca28517063400f8d330ec610cc02c88631919081e0108017003a003c4f4801f006e0a2c57b82cd0522106c10387cf0e963282103c47719160b1c10382e302be18dc37d87730ef61df437986e5097a0984111934102d90a466448477093e12dc39a90ef0af2322a145caf7006e322412a828b058e11dc17184b10522218c9da8712852311dc24f8433096e507439a8123182e1af4174826505220c340b6853724461dba145c4b10ce61c8c3e44037831a2512007c037070a003a0bbcb1502ee23aa118c8c3117e10ac43141778e362c12088cc9f089a257201bc017003a044401b818d04621a3ca4085a3010310cc171849f02ee11d425b87330e6a43bc1458919180e212c0408feb079e505c2e685810b060c1a0bbc4c7093e12dc3998c0502ee3262118c231002d0c5624f83150e3633b4562856f18150c5648d88dd0b320c5448a42b1893e253c25b87350d7a30345668019124108c60c683ab046210cc15842d183d605b2158c475093e12dc399873507a60a2e16682e904ca3f4c6f3894c846310cc0c683d5085a00dc05e929d031a0b8c24f863b04621d8c2fe828b0d2217bc9b1805905a20ac425b941d0e66048c3c092cf0fc2301c9658c0287ab10cc1ea842d992a3264250894a87ab4ed424f8059096e1ccc39a87810d7a01641ea8459259610b400c8c8287ab32144a6801915fd0eae01b818d07aa02f494e83ab086611d4171941d024612b41e9cc031096014c48c43ab806e12ac39d82e309460eec24587db07a6106c4a5847707550f4e1dd84ab102a13941e984c2894700dc39d82e3129e128a1eac0370e7612e426f88e315f61fec1ea805289bf12e4171843308ea127ca0e84b702461cd425690ef0af2300a25cc0370e7612e4263c477129512e601b873b05c6128e21983aba83a048c2568c0481030b2404040f781ee27c2137c3ab117d044600e801700420444347818d04dd0be6164947b0f56177445c87bb137d0b9681288c284df044421980372902113c4f780950b4612dc39a826f05f20b94a0b83cf0c0618042c08307116d0be64c694611185))))) (q (q (q (ReplayFast.packedGroup 6 0x12c4140868b031a01240da825d929e2334240849f096e1cd487781cf862a0ac20dac1b50962003c06982810d16063416681cf28864ea413393c506f9073e0da800f01a60a0405f8267073a03b4059832d06dd02fe26d84b10d1606344a782cd00924c2c081839d013623340b586bd0d8a1cd43bf84b7093e02fa0dac00f0962034c140868b031a06040da813585ee197c3058134836b003c02482cd0502130c2c9831704d2066c2ee839d21ca233408180e3056225c20c0c5950c22130a069c4b10d061a2400783ab01a608c424893c30bd21d8413282eb059a198418681e303c204cc06a817f8166000a069c1b509621a0c1188491001e05fc06991170a9e47c4296852b049a48f43d140d389621a240c681b502fe0604a4b84b10d0608c4007868901b612440c682eb059a0eac024883f0402080c22b81d903b6013c12f83810b4a1354012825d00be09f41e185db103e10442ff849901a61ccc3c089d91bd62fba0c0c049001e51cc52184f30e661cd435e896305a6235c00c8a1a82ff06d4258868304621244344818d001e0b34024817f010e0e1c0c085a504ba017c3cc82690bfe09ec1ba81f5274a073a12fd11504e603520dac4b1088a1a0c248800f036a021c1c381810b4a13320e7c1cf137e392c60741cf839e127c72584f30e6a248c2b18ace839f025412f84f28303021c1c38180836b12c4222868309221a24166800f039e0ccc0da85a5099a078c30b86608463135c26c880a839f12c4222817f801e01242588689059a0bac0c6817f0d0612440e793c30b4a17a412e943710ae0e74195846301d24dbc20c41cf89621a0c2489247036b06d4a4b836e836b0cac0c0c4bb0b2d05fe8ec93c1056e21749c64175862e130a002c2f704ca227492281d703a64d341088005281d02fe4b780bf12bd05ce1328739000209ea039c07d03b201ca0b1d3d10e69044e0898024826f179c077413587964982098d4970401045606f82f526f604dc09882b5022702cc05840db81061d42050c0db014103d6a21889e81af054c7c640d389e612dc23b89328187073c0fc8114817348bc0b182b72779012ea3b8d791605012600f800f01a6012c07a80b9084a01240ba83b901be04d405980b1076e0cda024c00f01be034c06b804b01ea012405c849b07de12c4061844281af044c95340c3891605cc1de85eb07d6040c7fc85ff09b60ee416d80c30306037c98f82f5100a035c0c0845d22f2026c05981e1049a15f430d947481af3f5c08a404b8172126c1f78433030603d416d894f096e1ccc39484b1087e003c069804b01ae05d6a4b933881af17fc06f8123022632a453c404b817203d400782f507f6012a069c04901ea0b6c00780c30306037c98f80b907de05d411984b10c3a035c7fc81730866110c13180d281af126c21980d680970fbc3f286ff009505ce24684b482c70a8491740f581ea007a0a1d22f056e084432d845e81fb0adc87240f9856e11cc1e540f5801e037c05c83ef09620124007828b01ea061c34340c5a7f23f1a03dc2c708ee05b2024c00f01be060c024406d83a6075c7fa824c8093003c17a80490302215c00f404b87de12c421f843307a9012600780c500da0bc405c83ef022603f40da863d1e5a364c2c985950c3e17ac00f83ef0c3e175492683c702fe12c40b183850916105c23e80f91a92050c02483e308860ce4025817300f616d45f1407b9dc601ec84641b5803e03f405c83ef001e01b425880c5022618740ba81b5084a08c411980d39eb6436485180570a42034c35a870b245a46c20dac48b022618747fc8443010e08c41b784bb025f15142a5805e80973cec754804b206903f6007806d01fa044e0eb8d9b026a04bc10881b5004903f606280b907de10cc258843f1c7a003c17a80fd0cfe007c06280b90866126c16d80d7929e027612f84b680db060c00780df00da35740628d93001e3cb42c980b907de02742ca863d0cfe0bd47eb82490552084406b830b003d035e1e980d702250f4e92694250c3d01b600780df003e003c03683d287ab3f3c85183f921b10f4e17a8857030101b6036801e86134ef4033875880db003c17a83090552092403683d5245d0c261fd800f01720fbc11880c5030e0f4c185821705ea1b748fd80fd28aa4e640129337020601b4126861b119a444c9238adb113e05b41f086c5245a0dc43bf83088617085c17a830b07f704d41eac12f06f90f4e06282db003d0316062801e87530c5c1de83a8813b0adc132809c879f107467d8942818b003c0c384b10d12031434541b5836a4eec25943c5856e09a418b824a875718f431d868287533f8ca2f8316870f076c2a2820086171b749e080fd856e03f205cc18701710c2653388cb14ca1bec5074307821e0092139c27327850bc616693ca84bf1cd435e8bfd1232006456140f581be12bc07a8a3f0b22097c6ae82b70552093439e853722b209f2145c2d9270217bc2f482c10b4a09342e1852d04b908c606f82f50dfe1b0c1249115222614c41e5421785aa02f488341d584160b542e54173a0fa01ec7694115a56a092205cc0b9185d031624893c3231617bc2f4825d062e474c29b86c281731d1400740b18422463a01bc3bb276500764268e86801f003c00e8017004200da048c8c113ee00644c54037803e109416683ef01620b8c0958dc1044a) (ReplayFast.packedGroup 6 0x22c01a855721a61464657403583c2037412681d300fa14bc3fe402985de2fb200cc005005210cc258843f1c7a01240a0800f008e00640c982d711360ffc06e80bb092603340258035006e0bdc118813300d9012e06e80728053003c02384b1009200640c982d711360ffc05d80290502003c06e8049006e01f407740378866259424f861b096e1cd48779404805310cc00780470962012400c819305ae226c1ff80dd017605a40028385006e01f40ec874d049a111423091152226068c78e8f5b1dba409c86c808b0052148c7129259014900de00780470962012400c819305ae226c1ff80dd0176001401ac4b1019a1114230855721a625945218471149216b443c8a5a8033003c17582cd060200160028a6109620eac024800f032600dc025801904ca0bac166805903ae074c9a6889d08e600d402fc0dd19c5016613282eb059a011ca2a80d30cbe1834309939d0166000c012806701a9006625880190009012e13282cd008e006442984ad0302164c18487ee806f10cc01b4047842203641bf80ad013100de0028a610092003c258819305d600dc0a092090032012c02383a900ce030c0ec82470225011e1c086f10166009408b8083008d012e2588049000a29840c980370032032c02585f300b2110c02f83e880b3001402585f309ae012401b800f096229840c982cd05d6050400c80b901964824058805927520e74081809b017e11d423b8920817f12dc39a86bd02d6246205cc49b0e3d02c6075807f01710166258804914c2064c00782eb059a0dbc37f858500b203bc124810301f9012e2588049000a29840c9800f059a0bac01b81410032032c90483a90702012c22180b1113e1c841e282af03ca1352058ca610bba1adc466861b096e1cd48778feb1495012e1c081bb01620dbc02586ff078a227a058c8572689012e1ba836f22d21bfc1e290e5073900de2588049000a29840c9800f05d60b3424583ab077600640c0804b016200dc26d806708e6030c07c82b903b2125c1bf8752806f060401b854e8163060417582cd01b6097c075807d01da013c0588497004a190407c403783020bac9c98439274617ac1ce8037021e0c5c1e583268097003c2588049000a29840c980190502122c02585f3226a017e0818059919a186c02c8735096e127c4b440598d7a1084a48404b830204d47fc817480334ed434140058866017c024800f00b20bdc0258265003204e40eb81d3269a3f8c20092c1273a013c00240198962017c02480bf0d1606344a781430e6a1af435b8a79119a1c6c00c8a18817f012c007813900b1012e007805900be01242588141017e04ec345818d129e050c39a86bd21de012c068949722090346024854b2752040c06881cf04dd034687a82b10901030e0db81fd03f6142407580c2809712c4007804900be01640a080bf02761a2c0c682cd02620e74007930703b60764024894f02861cd487784b1087e026c05b80ad01da034426a804b02da153c18a8457126905b6007930706e607d413d85dd02cd04c6024805f001e01642588141017e04ec345818d129e050c39b869d0e6a1af416682f707560f1409880c901ba03ac0748ce304020b0c29d8245254a45c42ff940f020605fc504829d02da11a4490417f80920342098c00f00b20bdc05f83c50092017c258814102761a2c0c6894f02861cd487782cd087e09342ca81310a9e1d343f1809b227a03449e2827d0bba012c0b3c94f056251ec46e404b8d7a133c0254143879e1c7c25b413b85ee0b6433982310326058406080bb0dde0c5c92a8211048a21943a6807384c601ca05fc00f00b212c402f843f009204ec345818d017e3bcca4b8166817f012400780590962017c09d868b031a0b3421f814309ae02fc075858502cf486c1b9825c817f017c02c84b1001e012409d868b059a06340a182f704920adc05f41438092003c17b84b1087e0f1444f934b0aa247d412e413b85ee0eac24886730462064c06080bb00da04cc06c80dd04821222099c0bb018205040a1806301dd01b60b082d905ee0f149e182c30bd2084418b886501ba093202cc4b10d061244344818d001e0bac02f804900b204cc0eb81d3269a01b4200917d01d64fbc449413384ca0b349e185e901a618640f1883308024f02069c265059a059a04ec40127310166024805f09621a240c6946b00b20272068d0ef090209ba02fc4b10756003c06982810d160b3402f8853095a1a34099813b02fe1ce202fc00f01a612c4140868b0302063416684ab075601240da805f088a03442a794432752099c40f93c522ae02cc3ef40d18302063416684ab0502036c12f80eb00fa03b47ee80b109aa00941e1840f0822207ca07405f836a003c06984b105021a2c0c083ab010e097c2a580d1056e09a418b928d00bd03460da800f09620eac06982810d16021c12f854b030206344a782cd09560bdc13984e90c160f040cd85dd01a20ad420940d1836a003c25883ab01a60a04345808704be152c17b82cd030209cc274819b0bba182c26183c1031a253c1b180d1056b0e74091809b056a127ca0e84b7053a1cd435e90ef02de191c49042b5809222dc0248480854315bc98e42738bea035498586c704f5097e16682f701b6441410081d9009e097c13484d5062e0e0212fc18105ee0354161860b0486130a0dac00f01a6)) (q (ReplayFast.packedGroup 6 0x1cd411d8058819b003c5d740cb801e007c05480bd01962edca408b8a8197003c23b82e30a662ed205ec00f00a7014c5dc40a98152003c48340a9801e079a029c0031716014c00f80a9017a4472054cc530006007c0c68187015226ac5588bb705920f2424f890d08061eac39a848f177d014e029873b003d014e007818d0042005c4838bb701522ed421989ab105e014a054c003000a19dc5d880a91465030e29682968177018409f40a9a58e18ac2a485c8814b0efc97f4095854e51c2014c0bd0d41001624d801f084a025400180050052029423a84b70e6a43bc06180bb031a269c0958cd1044a4b8c5bd82e1053a005c06486470b22093c05487e681870254212849b014a11d425b873521de00140148003003e26ac6688225053a005c32385910b8a19dc481848f0fcd02960028029012a000c4da80a5121e06345ca40a58256000c2128477044a4b8c5ca8017019232b2002c095000a063400180ca800b0254212849b018611d425b873521de18dc001801f070a0294247871b05963fac67689ad1782178c00240c3812a000c061818d0197269c6538b968187025400180c3020226d4487821317a9030e04a8003134e2e5c1098902814b22bc6538910812b061c00f8021012a000c0c189031556147423b81e88053007ca4080a5003e12c40148192812b037c17a811f041602f4a4a80950566163c09b8248812b525410b8094818302340de40bf85de4b5205cc2cd066501ce8818072816300ec1ce40ad88f64d82052c45b0641027e20d83608133136c0cd4095a3e60702048c43318bd023605a81d48103127c0a2407b802e2c92039c2b7050d01b60b287d880cf1a64049404b81ee265a024c0491dfa087c77a4049a002204c8264037893e058c25b402985be1882011c49f08ee12dc431873321da4edc39a86bd08ee0b1c03d9477013e03cc876815f000f18e41738199000d00660f68c20800f4edc0038d0c8007000c0078217003d000e001801e802340246d78a0918f25072002c15f096e1ccc876873505ce40246d78d0d276e0ebc2ae851b0c120fdc37b8719011a0dea001c433006e0064201873521de1c9423a801100060014007802914c2056c081802300921794162947b157e1db456b40498b220b5c0b084030e6643b45ee876d248a30e41088e5307fe03242b9402395ba008c6204019802200dc0018005001e00a416b8a6102b60064238943f0c42310200cc103093e12dc39987350e521c9400c8be5189e30fc3b68c450256107c3138ca88033040c16b81610c7618849c0823117ce31042ee85e904ea0bbc319841f01aa0a4c30b8c46802300dc001800f05ce006423a8403283a28246d78735024603242ff90ef00520304530815b2756042c012804b157e2f742f28010803300dc653803700060014007802902c20b5c530804908e250fc5ee8c390c764e04118863305de09942f4801901a901260ad810b01820b9c007941d141236bc09180c90bfe4eac012804900970bbc0f087e480930a2c5f24037800600a45308037009225ec1ef89ce8053000c0144037806e000c0028049001e27540ad8047051603741ff4037806e000c02489d70092001422d89ee806f000c0248037074a275201bc49d079a12dc39a86bd0101000e0c68433006e127c0018475000a003c16684b70e661cd4877804b00ce0994347839726fe379c02388eb28f6177444993bd021e00940f0927b273a01842df820111ad019e00282cd26da003c00282eb000600dc033804b093e11d425b873521de1af449190f51af20f647f540598a3643bc7f585cd00b1019e24f8475096e1ccc3c08deb2592146c87693b7024a4fc410282e70e6a057c300891900b343bc31b82cb19da3fac1d786f309fa1574187404b893e11d425b873521de1ccca4082cd00960994347937f1bce05dc9c289508097127c23a84b70e6a43bc35e87330c6e5204175804b05961c6c6bc8ced1fd62b1404d85750ad6177c02c8c0f254a1f1202cc78121da057c17393f1276e4b246f58205024a146c1d7830f0de5012e24f8475096e1cd4877891b0bca059a01bc433000611d40029481001e0b34024804b00b209943478047006e1f1c25b82070e661cd43c090ef1bce22ac4618011089617742be8893277a4e741834037801e012400280470d1e099423a82cd012a12dc39a90ef1bce22ac00885dd11264ef408787ef006d016602489bc8097001402582650d1e11d4166804905ca127425b87350d7a43bc6f382f91155012e02488b126ee26fa001c18d000a0b349b6804b000a5204007805900ce10cc2638265093e0bac16684b70e661cd49bf86bd12ba2c5403d94770206026c955925d26a217ac00082c1273a000c06a81e31066093409180c925c5019e24f894f0f121ccc39a937f0d7a044202cc00529023012025c005290206340248005059a012c9b68a06809701244c588c1058e113c002800f08660bac166849d096e271c39a82650d7a024403d816f0206026c955925d26a217ac00082c1273a000c8fe80d503c60934330883301d6185c2008303273100de93d8024806b11d416582d0805301249294005800a007a00cc61722c1001600780050962012400c8a6105e2064a00cc005001e011c02484b1003200a40c982d70176226c1ff81e101ba12c406684450866118478e8f5b204e) (ReplayFast.packedGroup 6 0x30461a808d0c7a0bdc98886f50416092416a8089015603640ec910701361a9453e40dd83222932021c043000d0366316817881ab06140b4409d84760d441a28fae80bf04ac4de400d83220032014d49f1bd5003602f810f030e017c007800d00be4c1409a400d83ae0034175941f0742184c0149177113a197c075824b040207ec28583ca8053075ca0f82a91b36076c07080eb0a9600a2027d0550b4e415a023c48703090036006805f03224b5c087400d85de017c006830103220a9c14981d7021d003606c804705fe0032023c2ef253500360c88185031a017c023800d009e035404e40db81fa042c06f86b301b9036612181f081ab011c006837c809f094c8834047831a017c027826b004a011c06a8253223903560c88185013b04dc0ad80f70d660512027c04f0322061c2be82ef00be0a4c14a824302460b0c31e800f21d604d202fc043059a06340c8818500be040c04e866103a6035404e866103c603d4186409d80be040c0c88185031a0994166804305de02740f0828f01b20e0406d813101f2038c2ee93bd004a0664904811281b302740eb805f020606440c2818d059a010c06ac24301aa177413340d583ae0784132827b19fa05ca04ec05f032206140c3839704ca0b3402182ef269a027406a865f01b24814918840104f61a0c32f85bf0c32080426d81c481b3197c177934d030a103420486830b7e0364075803d049208443f740d584ca061c02f80f5013b14bc30b939d2395017e0c382cd00860bbc08b805f0a5e14dc12680eb0a52027202fc2cd04ca045c13e85d126a200040c8818505de03541e580f300be4f8a04ec2650c2e14dc9a682010139045e166925d0002198418681e103c60c64286824301eb06440c28265273a0b3402180f50002497413e80f30632198496b850d03e6439412080ee81eb06440c28265273a061c0c682cd05de0e0408191cb0fde045c9de803d0bba03d496b826781fa038c06f40f5851e1034204858b01b30dc406c40db83220614132939d031a0b3402182ef070220cc1868de303c6099c06d80f301be040c07185dd01ea170a079c26505de000492e827d26a2503c18c85eb01a9036e41981e304ca378c0c8818d05de0b3406f80db26ee15bc07986a7241247f4184802484cf06440c280fc84c7147c6c2425f90d6240a03ac07507ca3adc19d8ec4847f150c43041438212050a017c2cb047e00ba12ec57f259643ac8d286af0f0900be2528639005d091e1828292848b0614069421384260d342818678847f1294886423b9f863ef419d8fb284632324528822fa6ee30d2112c06f25d5084e1a6821306a60cec75e42139d620d1c8334207857a1e5a055c20d015608b2058c0b10322309a056d0a70bca1de439380ac840b417c9fd905883db095408541eb874e30820aec187000d00be0ae856d005d03e607c819111bd07a60f48f6902a63a220f4c14d029239fa0f2cf9302923f4200ec01d02b2055c739407580ea0f941a3835320dd000615d800104f106662f2813082f7061434540d988ae080406c417985aa0b0c24b872f016a0792017c2cb0ebe1c5c98e8773005e43b40cc817910e205ea0f3c6ab105216bc2db90da83cb0a9c11741bf86a606fa0edc2f3062e4b0a0eac63b27864ed43b341399726064409c4003800608fa0e7c00327d5061600181848383000c8fc41bf80060eca0dec003138506de00193da836b000c57641a380062c2a0cdc0030761060e0018c108303000c400417f80062a920bbc003133905d600183ac82df000c59c416d80062e0a0b5c00317e905a60018c1882cf000c6044163800630ea0b0c0031179057e0018c4882b7000c55b414580062e9a0a1c003177904ee0018bc28273000c5e5413780062f3209ac003179d04ce0018ac88263000c586411f8006261a08ac00315f1044e0018b008223000c544410f800628da085c0031429041e001896c820b000c52341018006295207ec003152103e600188e681ef000c48540f380062a0a06fc00311a103760018a7081b7000c54740d98006298a069c003192103460018c8e819b000c4a340cb8006300205fc00316dd02f60018b628163000c63b40af800627aa054c0031765027e0018a0080b3000c58740538006316a01bc2e7094a0f9c3c286c91bd605e42ff80ae80173dec7c5833f1f0900260058009011a039201ac50b0eed00a63fe85568047142c0fc855280431a5c38e401f8a4e02fa008c39f013e0044142835320fd00461af9452801f000c4d84007800630c2002cc930007000c01181871356014c1738021000a007c01480071012003c1658477173610c401b8b7f02061c3400881e106f9001e0108053093a00a438d8bae800b001c0028bb08053007c003802329022eda011c007001e007c02c80df0046045405b80b101dd008e0028b8e800f001c0c38b8a800f26ac0298b8b0042003c01193d9176a008424e871b059611dc0ae801f001e08cc01a81eb0206041c0828d79000e026c3998773096e15e420d91e71565008e5da843300a600a40108023156100a600f800f00522eda010c021120d001e876800680b3494c010c00303cd003e010800e802f455c2e1400f802e003c4d54017802e127c0af800f003e0b8c0658475017a02a416581bf0e3603345d88809173610c401b9009096e505c50481050e66))) (q (q (ReplayFast.packedGroup 6 0x1d0c1ce8ad30ce20a941549113099203a4076824f041609545a1425d84ba05dc0d08eb284bb41a40e28ebe84a710bc6164251a0fa3b4c0ec90be8497062c0e29094849309240bb81a11d6d092676281c520dd084610890971d9e062c83c4211842241b40d08eb48423071410840ad989630f40568c42848f2b540568ad6848705cc61042418482421c85b81c51db90906120907d03763ada120c11b03b63b4a11ed0b7210e07140df81771dba434c89290a28477423411cc38f1e0d08de2df85568417082c8189041038a3a9a116c3970325089e996832481c317e4070811d1f1d088e769818b213503662da80d8843f0a9491c42198b6a00b210bcf4f03a63cfa109d07b2132062c76842119d8605dc767420f851a1624073420d985a03f4610420b841606ec08d8ea084173a940ed902e840f147c02a823d0f0501e602b807903fb467c0ba4181817204120b8c1712789047e08f8181047208d47d141819e4a08dc795411f9f3a3ea411e8f2681f30b2c16480f880b328d40c0805904ba047a0f9c5d104a1019e0338049032e04920f5c2d5045905d619c817483cf0ce418e41e3867246420f0c339236101e619c832280a701e402941db86ae014a0ecc35900a5074e1aa8052838f10d402941c586a6014a0dfc35100a501de03b805283770d7402941b98696014a0d8c34900a506861a38052833b0d1402941978686014a0c5c34100a5062619f805282f30cf402941778676014a0b5c35f00a505861ad805282b314f4029414b857e081a0a4c2f3048d050e1668278805b00b40df4073857201ca02ac05504c500d62968034813313a404c4131808e1332000c2ad000104b602393c2802b00541cc411b869e014a08cc2cb0c6e065c37d409f8342039408d409da3da07f204bd1290e62193203ec16101a2047c04f86fb001e0b343bd86e5001a09940bb8223034a1ea4055406d8b0e0fcc1f88faa809f0874280823504b21bac37487550b3e1342025cfa50b0e0fd481e403f84da183c8c092e706fe1fba012c1e71052013c41485ab0b62416a00dc527090e132425f864d03160f5c97f400b80360462001c185008e0b740e991f3030a002c260806d01d603b40c880470c76000c012808300fa04c41039101171500960c28191149d000e0c28191149e000c0c2800b098201b407580ed0322063c94b8047043218ec041808700a646cc0128435007e02c461e81c5025900fe21a853d03d6410485681f703f20782012c11d01f6081c880400380da012c01e800301da002c0c284c1007e064494b8097004a08348808a56804b009403e8a56812f01b4025803d000617c4076800b030a130401f80eb252e526442181bb004a014c8d9807d086a14f42ab816a8097000c2f883e8800701b4076800b030a130401f88030312063c94b82dd27a6000c1f485ed045608b40e3807d03fd00fe94e804705ba18ec1df80968017061403680470996129c005808700a646cc916400b830a011c26584a7100606240c8800b030a06443918a2c801705245294003816a020c042803f0802089c02991b30aae050c105800b013a16740a5804b000501b603681a7276a2e2a0aac82b02b205347d34135826a0564427406d808e07640088289030a063c94b81790a5615442a7806d25d61bfc03793c5255e06740a7c823029e052c0aa8e84833b01b40ec8179008e00441448185252e14ac2a792eb00de063c9e2819d0272023e2da81e880db076402380110512061494b81790a56153c0d385510312200c8f982dd0c76129c196808f037206c40368743103649c20d8c62d04a604f407781b10dea07fc17d910108c906e60ec8185008e0044144929702f214ac2a7832d0aa206248f9818f05ba04740dc8253023606c407741b9830a129c023863b00da083c939408f83b2061402384a700220a2494b81790a56153c196855123e6063c31d808f00da1c3410792730239023e0ec8185008e4a5c00882890aa2062416e825301de06c4047417983b607641b68053030a06e40c78179023a097c22a4179808e07641b6818500220a2494b81790a9d07860498f4d211e406439f907083b707641b6804700220a240c292970a9e4bb40bcc179255e14e4296810a8097012c09584f680eb01d402941d9808e061416e81d3899244a20e2cc3d021224b2072c01b002a03920a1c0b5038900760a1801c836306c40e2d15d0341069e0c88184829f3e247b2814f1cf50046008837500a506667d381879f8216bc7e5417980a6155c0084173874e014a0b5d07f215a0cec84e414992ca296c1c48a50828705240a8814d1cf904d676381511d0904c623183c31086009200bc707002d049618f81251de2087478641258436087c7f74091812211142fc811d038203847c741218cf6048208bc1330d6605aa089c1870312001a085c36f0426014a07ec31100a503de17e82ff0585014e60f819100a503d633a84a9053d037e0c680068017037c00540f383120612070c14301ed037e06f8f8706763dfa06fc34501bd027604e8fc31f620cfc7dc40df86a23de206ec125062503662db90de8183099417481a681570b3492e408d8cf6288a035c06b2439022617b808d0c7a4c4437a8cdd0416092416a80ab01b2076402181911192010c046863d05ee4c4437a820b0492085c16a80ab01b2076406e80430322) (ReplayFast.packedGroup 6 0x417c83085a7209502be0008515098605ea025c15d0282110c025408180b2525c0c28101031a036a007c05900020204048855706ce0da4080800101a205740c2800d106601ec0f6800f015e044420a86150d0605ca057c12b084e3e9a048c001005a021c061408180b200040ae818501221a0c0bd82f3015e00b404391f102c6130c04040af800202440bd80b9021d007e02c8001005a021c2a78163003d024605780068097012c0c14081852601f613580ba80b3001c0c6807d05d60bb417480d5020a07ec0d28059255e05b202cc0cd000203440ae805902dd01f6048818d00d202a49a68123030a07ec0ae8001035e01f405a8859001a033406880810182040c12292270e2e0b8c2b7817e8183024403480a90cc2061405a802d060a0994166827d281e1774060848b0975030604880a90cc217fc000818d00d207ec13282cd035e033429d81850346091438b8de70ed2055c31a40b58002061434180af872e02a2048c06903f600040ae818501221a0c18082cf059a4b4c02291d9014102460b680d500d207ec0d7800101a2024404fc56f02650246000818d019a1c5c081937700d207ec0d7815d03d20504255813702ce4e8c08b40698002060408740098002057405c829708024f72000c0010195001621485c48003061406980070152063406682cd04ca05746f380010f3e02ba000c005000e114407e818d019a1a3c006807b0122000400482e302763704364815b0d7a3884247814480130574347800e800300045f580068003057405480010d36064c054800102ba0914057869b019a1e9400240018002061466e800d019a038461a40018152099416a8185000e0e5c174818d00024f14449930b281e1b8c9a583dd261a0c32000c001013e06340c2862d001201a204fc831016a03ba004d17d001101a617482d504ca18b498b818510664a2c06081df1c7e16842c5802480130ba413282d5112602ac98586e326a24d2c54b83dc80030634174826502ba002407480e5013e01a494e800103fe03da022c1fb0402011496941a983fa07820b9c59d02e5057e0af804e809301241c98ad08187058c061854e82fb06ec0cb811b1d55058e2ab802d222d057e0dd811b1d6900be173802e828f12141b484cb01da117489641378eca00b42ab40e1a6ee058a048c0fd0c86024421f80df000e1a3c0e0839501c103f60c2815f0d1e04da048c09101aa11440034091800e1a3c3218007031a12ac17686770cd20244087854d010e042c202801080db08dc01691f0809701b402540b1942203f450940258b860094068405d9042410202ac22115a1013e0a39078805b00b42a4854b039e01540fb91ed0162062c027805d1fce05f202ec02d0a9601548f681f7009e02c40c581cf0a920174109865f02fb05f42d484c901a105f61148ecc80bb14242a5805523da07dc313821080ab073c285802d012614242a4854b09ae06a483a90c3203a00e494886cf0b3e01747ee82831d963d4490f8055047207ba02ec02d03521424861850b012641d401c92910d9e167c80e854921260174707821502fa09020d4c1a90a92152c26b821d1fba1ff202ac0551d9a487c0ed90c91c0642c210ec50b005a024c284821d0db6456c11d902e843b00b410ad0071ffa40da0d4c4f5005a142c049821d03521b4c37686cf0b3e135c2a581fb1fba1524111821504b216a484a8e0f203d088e91f823304ad073e285802d012614242a4854b09ae088c0fd8fdd218e41f4810904b213608ec10e805d0d9e337c2cf81cf21950906119923f2181088e016854b03ee47b411140b1816240ba111c22320f908ee01c8d152522412410e90c28473197c889421f843e4f2a0dcc05d0651062e0c590711d5a06e4831418b8472076c0c5908e84733ae40bc8ec6809f013c83a4229849641da0e7ce0f046648fa0b9c1cf20c1051e76781db216502c6752818b206d013e849818b1d9500b628485490a9605cc01680b1028e034408d838b02ee013c07e81b501a20c6c26e81911879051e11d81730a92152c01680b1028e08e411480ed048108a607682288473071c1c9422981a2093c11441478a9605cc2a480d10476051c0fb84c90491051e11d81730a92152c01680b101a2142c0fd80ed099208e40a3423b82e615242a5802d01620344284825d063613742ac825f01da132411d425f81da0e4a12ec54b0a9220fa114c25d01a1051e834908d032e1324840404fa13e1324854402d8a9205cc28585090a96135c0a380d1073a0e1407480ed0452046c016817704be3aa41248e951ce247b40278e9e84bf03b4074825f099239bc7498ebb009e098e8f68e9c845303441ce80ed04523adc12ec4c9038e3aba114c0d1073a03b4114824f834206ec12484c920c908a6068832f22a613740b8827f0271051e2a4817301a20e74284854b09ae03b412e832f22a64a5426e8171036a3ed47c081471d6506d608d81c51dc6132476b41738a16093c0b9839d294a525404d81b5019a4c742b78114836b05cca52839d049e152c0c88927036a16d412f80ed04c506d6358839c82e705cc2a5824282e7093c2a581730a1614242a48191031a033413381b5059e08a495a814484cf1c5c081827f0289093e12781910489093e127824484c740d40e28ea884bf1324076820a849f152c0b985090a9230d46108003246e)) (q (ReplayFast.packedGroup 6 0x42ba029c063038e41048388017009200ec011809300ce014c847406780c644940244063809203dc7ee85352179014e2bd873e8093032402480170022041c29580ef00a604640b8915680a70044a3f8106809300740089295020d00f600b8011020e03bc01e81350a560cd408c920e807b00440839295029d00ee00b803b0092014c031811b02c2065c809900d0a560c6c08c8009007a055c7b7403d807a45f40a88f9e80c7005c029900f03a605e480d90150a560c6c08c800902ae3dc401e917d02a23e82029c053201e076c74d4053823606ec74b4049809247b407b4049802e14b4007403b80761fcc01d8049037e014c8f6902280a700ec02481c5224a098a027c50704360402024c03b23da404201dc01701ee041c02490111fe614b40fb804f0aa6003401d93d7073a0e4c0338ad08093014c08380f7002e05dc80b8ff30a5a07dc0278553007600f428493d7073a04940244053820e03dc00b907120323fcc29681f7009e03d42a9803b007a1a6428493d7073a01261f480b080733d047a481771e99005e00b80ed016a00e40e380490479013e0319250802f005c083805328fd00e60e3801700560e7408f80ed0122041c054852b0b7e114c25d80db23da4a542098039047e174403b804e8073071c00b839d01d2047c04880a90b7e03b408391ed1e66036c10591f30b4649ac01c80d4823f03b4083947f002d02d600b80b501de014c18d40b5802e03ac08380530e8d005e00880f700ca005a029d125016a071c2df80530a56013c8f680db00ef082c2d18121023e4044757908300ee081c2888f4101d23c12090c1350c4e103485a411f838a3a7476c8207050639ba01cc0390e09036e84080db215d02d60e3823c80a7023405a858b0a1202442fa85d3252a104a01cc05300723aba06acf2f20063f641039000816b14ac004947f016a14242aa91ed224a455c06a81fa82334a7c05a40d581aa02d413b8014822f100400e41159f6e05dc7e34111801e14b4293824d03a22d82087c0bb066104162d585b7206504061c6803080db3c140df8f188093001c083800701ee03ac076800d000e01b402483930d4609347998b5481ef041407b40fd820203f2083c18b02fa062c0838eaf02ee3aea083c18b03420714832404984560122082c10702c20412083c107032e046c8334107a0e605e4848410581ee06c40e9906281ab0eec06a404f809e057c76d81c52109040e0489408820304040cb811b2059040681b8179205d03f681c904102ee40c207bc0f720e241940ce907e81ef03dc8478189215903de0bb81bf213903d604981771fd900060a3800081cb1d5c00040e1a256000206fd2370001036e0da800081b3083c00040d5a4320002069c1210001006e00d800081a3483400040cd851a0002065c0f5000102360468000806f00dc00040c18ace000205fc743000102f621b80008177119c00040b98a26000205ac4dd000102be40180008157523c00040a99b96000204fd297000102462538000811f10f400040818876000203ec483000101ee33d800080e719d4000407189520002034c67100010166340800080a3132c000404b898a0002021c4c1000100ae2428000804b090c619401f840a036442890be801b06440004009831e0002003c4c9000302a400380090002061414880ca80130034082800d003e00241cb80250cc6197c0d9400d801a002487d80ed2649007e021800d803e001c00680ca803f02f400080d1022a095406f80cd000e00240ae8245146a0694015801f020e021c101401f80020334068856f0e2e040c0ae81b7003e02a2015c115000203442b7800902b2415200fc00101a20b8c08c8a3504c206940a140098012012c0b64009800e012c00f818d0012033406a829b1afa026c37e400980560024081800101a2012c0c680cd00a2027c38b405180960352004c009003e07d40ae804b059a089c0fb802d0a5a00040c2814304fe00748ef8439253d00ae004801f03ea057402582cd044e07dc0de802b00e201447b181531d050146004801f03ee000404780d080570634066804b030a040c01585dd00a100ae004801f03ea057402582cd044e040c0c680cd04f6057402581bd001201cc02c802b0c4e18c47e6405980960614028c0e302d100ae21f83c700020024296800f06c6057402581bd003e07dc028802b0c4e3a2a028c00902ba012c0de801f03ea189c7cd402b8a0a00ac0d686d523ca1c0c35481e700a23eba025c0a9000e007c0c680cd001207d4055810304ca0b3413d85dd01c6091200fc069000d003e2ab802d0a9d0026007805901da4f5c075801f000246542a884e10a52012c03d885304e205ec004822a80f7093400081850d06001c0e8866100f5012e000800f00b203b49eb801f0aa214a427080eb232a09342ab8369030a012c05786830169012e126800101a205740de81410332047c21380be803f01640fc8087005a003c000815d030a153c0b1852700961a0c05c801f03e206ac116807b01d60742025c02d00020164043854f0a4e13840b1815d015e110c631804b012201f40a4404b800203440ae81bd02820662007c059000203440ae800f010200b4043854f02c61384293852b009602e405781bd0282110c6318186817300040c28683000e03ac10f80b583a205ba025c00101a2061402580af0d06) (q (ReplayFast.packedGroup 6 0x6e009800f006a01b40078035003641ba009d07d001e00d401880ed1e2e0e44009401b801e0e8c01a800d01d6018c07681f7003500d60308407006900c6007909b031242fc1d180930a0e5284825821b0062013e0758f548003005c000808700ba017c2f08017010a002408990b7009e01960ab80591f19017e00b80ed010a00240898f1d009e055c02c8eea80bb005c04280090226421c02781571f06016691880bb22f9013e0a88076806f00dc1b5800e809703b47874037801e01dc1b380ed02a2009685b908721a6414c0138f1c801f003c0128709006e44942e34037801e009400b8709001a0a6401b804b0d460a5c02790bf20b243842d78be2809f003c00b802505320a5c0278629219d013e0df810517c5012e0128037001e0194384800d0096492c06281e5037e041452b404b804a00dc04e4035821e00d2012c00f00ee0094039811300c603ac01680050186017c0884039a0de426c81f8f4b009e3c3a012c0050049006e009839d0456006c7aa90210126412c43d907c803705dc00d8fe8804b003400780ed002e017402580910012155c0b180830832118c01c839b004a0312007c00f00b207640b5907c80b3019c769400f80ee023476f8059011a3b7c002800e80b314b429585291d3e3b1406083f900b102360a680779f8e01dc7db407b80ae06a203bc0771f5a023404b800100f63a3203bc08d038a01dc8928e8c811b02347e88eef004e3eb2046c0ed0119025e04680ed1dde0e3404ac00d184102367468fad00f708647ea407380ba03da02ccffd22ce06e2029c14b03d5013625d80cc808b24ac49883891165010607c8c34807b0db408340378a56003a002c00d000a30dc03180cb17b500160068045006e014c089802b009a002432b804101220204006847905b6034c0cf927125da17142e4800523c215f436f823f253207cc01e93030832048c87589cc80a70134029800d1859014e02c805326ee003461a405980120156006892680a701340048037008e027c0298051034e00dc1068927185a2b4c610810901463e0c1048f0680a70134079800d139a30b41c48c2e809b00dc05d800d008b044c32b8044808300dc004800d008202ec046847880830104024c00d185d01060068113002e0324020403780e6016401b8113008b30bc020cc37194e273201bc07b00b20104089807b00b230d40398c37139a00dc00489268083002423c403d87820ef422040358882005a00dc0551e0e05dc7874013a18e42a40bb908c8017011c0d3800b0b7e038489482ab0026006c01a40138026002c2df80e1034e00f401ac0d9002d004e023800b0b7e44a415282a701be149c0708053034e014404680bb0aaa025c2e880130e120122009c07503ee0a4c5bd400b8a4e003c0d3800b010e45940968a2c8017149c0078035010202bc0488009008e18ec923800b06da165c196855f06321fdc97f83bb08161ab400e400b8082149c00780350102044c057800303f6002c06780ee80170204004800b003a485400991d9245604f2020c0470a4e003c01a8081022602bc0488009000618ec096813105b217c48b2855f03f61fdc06780ef0026082492e813d003900d6293800f0006011c01a812d02620b6407085f122ca157c0438041000e0024021864b04f208241b6806b01dd01060708007025a09dc0708047022600741b6804303aa05941c140358a4e003c001803b02260104026850b006a070c0e48045022d01062938095001d002e020800b018d0256023803b022602bc0d3863b145a04e45bd808703f6075c9ae81dd01721d242af800901b6029404a801d02aa04d405f85b507b61a9c23640a5880204fc27680a481b7011c08e9271003a02fc09f82ab01fe4bfa06cc54d1459035e009921c81ab003451d40c9801a01cc03880c90a8e03642a68a3a819301cc2e440c1a156433c0d08ee4816b426c85281bf20dd02c60e281bf1dbd02a675b816b211101de08a8fbe80df216c763405181220204028405d800e0174003806f02ee06fc852405d8182017485f406f818201b6837819d2111019e0df8eb680c700345274055871e015202ec1892135014e023807b0dbd012601d80070a56003c2e28f5f01de484c3ae80a0807b110401dc03b009200f409c800700a63aa42da8ed280a7023c004811d000e014c2da80d680a7023c004811d000e054c7bb403d801a00f2024c08f0092002408e4049800e00ec77181531f2d00f600393e9145900ee043800d1459009e2db802680730eec07d402380de007200bc03b0046005c01e80eb224a00e201ec03b002e00f47a08f4d038a39ba01ec0232506041a01dc023007601242958053050600f2029c023224a012601d8017020e03ac7a381791e7d00ee0118017023606ec01d8107250639aa01dc1970236008c00b80eb224a3cf2011c0170022008c01d811b02c203ac7a1403b8046004400b80eb042d008e00880171142004400b80eb1eae06fc7a040178092005c07b806500a6071c01d802300da022c1f6870721a206fc841402381da012200bc049224a01240e3803b01fa005c83285251fca1f7200bc0fd0092005c02e802300a6071c0bb80f5009e221a02ec053038e00ec0e580c9002e14ac29380fd049a3ccc5b285af214205dc8414053838e00ec0e580c9002e410411a806300a6149c1268b6500ba) (ReplayFast.packedGroup 5 0x1400480550002000c009800d194e30da000c00307de004c008800d002a000461a82cb184244ec359877315a62e2c876808928062d0a001c00d003630cc0018071002200340078c2f010202bc61a93770ada1acc6168b8b263a2b4c03e83bb0136014a001c01300220034004800b0086001c02481cd000630dc00b801b08fe2154616801915a6094c08486bb0d7e0b1c01490ed1bfe0a8c39386030c024edc1da837906ee0f4409480dc8037004404a4017802600440068009000630dc1dd8dff0d76006200ac00d1865002e006800f0016310c02880bb008e08bc61e400b80220034007804900a2011c61a8c21002600340178c368003044c00780af00d2023c005814101c20004004811d0141002e0348001015e000c03880110012039c005810b00d6035c0104013801a044c4e640118022001c007803b01c2004c0478081000a47cc1ce809b002d004e007800d000a044c00880070076038404780810056002449680130462011400f8913005a0132009c00d001224a2008c00f073a03b401e80150022004a00bc009001a010461a8247054202b2008c00d015600ac25d800f073a03b412d80170262001400d8685002204bc00a80b701a211ac42b8009007e040c04c917d0bba0034004801d186a038c489401d8db200345f1815302ae3b5c2da806e803700ac25d800f073a03b412d80170262005400680090461005e00a800f073a03b401e8009023a005c06a801b00464baa00dc00f065a1c340594017801e0e74076801123e602dc96980d108d6215c01584bb001a04bc00b803f16f5005e01e86ff03f50056007839d01da004412d8453005612ec002800901ca44fc8b2812f0bd617440ca8015017a4baa009d2eb044a05c400e400f802e004c00b8007001e0094a3f801a804b094405880a8801f005c003801b080e003a010c01301dd006e00b8007000201d2009c0070003004c0008013003642dca51801b002642dc0048113002e0214032401b8026005c0428009022600dc02c80ed0036055c012401b804e3dda009c01b009e004c1b4801b217e41f4076804a803703b401c801b002602041b4807f022603ac09f803101e2015c01a90891e3e00cc1c6808b00f600840ba403981d600e2013cf831f26009c7754039803601dc009836901da00e485f907d1eaa012e78b804b0722431a025c08b006613e482581e30e0244c405390c68073016c018803521123c7c019838d011601e403d8175024e00862698020806b145c0cd810d00f500c67ae8f3b1dce009c7a2401b80260d941b4909b207e41bc85280270095004e00780350026006c0bb80b507463fc407580ed0071)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32900 : (runProg 6 (evenMask 217) (s32900,get4 s32900 0) p32900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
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
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h39 h60 h64 h72 h76 h80 h88 h98 h103 h104 h118 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32900 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4349,(R Z7547 u118 118),(R u1 Z3 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5305,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2221,(R (R (R Z5682 u27 27) u39 39) u103 103),Z2221,Z2221⟩,⟨(R u60 Z3000 60),Z6576,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z177,Z4620,(R (R Z7749 u98 98) u118 118),Z177⟩,⟨Z1358,(R (R (R Z5396 u20 20) u39 39) u103 103),Z1358,Z1358⟩,⟨(R u45 Z2339 45),(R (R Z5818 u39 39) u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3310,(R Z6763 u64 64),Z3310,Z3310⟩⟩,⟨⟨Z455,(R (R Z5115 u26 26) u27 27),Z455,Z455⟩,⟨(R (R Z1654 u88 88) u92 92),Z5489,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2529 49),(R Z6082 u118 118),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3635,(R Z6992 u98 98),Z3635,Z3635⟩⟩,⟨⟨Z776,(R (R Z5214 u39 39) u103 103),Z776,Z776⟩,⟨(R u109 Z1917 109),(R (R Z5592 u26 26) u27 27),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2802,Z6366,Z2802,Z2802⟩,⟨Z3880,(R (R Z7252 u98 98) u118 118),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4416,(R (R Z7611 u64 64) u104 104),(R u65 Z31 65)⟩,⟨Z1114,(R Z5330 u20 20),Z1114,Z1114⟩,⟨(R u12 Z2246 12),(R (R (R Z5717 u32 32) u39 39) u103 103),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3050 u124 124),(R (R Z6610 u104 104) u118 118),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z265,Z4708,Z7778,Z265⟩,⟨(R u29 Z1476 29),Z5424,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2394 45),Z5858,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3337,(R (R Z6819 u88 88) u98 98),Z3337,Z3337⟩⟩,⟨⟨(R Z511 u76 76),(R Z5136 u27 27),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1765,(R Z5514 u26 26),Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z6144,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3701,(R Z7029 u118 118),Z3701,Z3701⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5233,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1975 u98 98) u118 118),(R (R (R Z5617 u26 26) u39 39) u103 103),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R Z2839 u103 103),(R Z6410 u98 98),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨(R (R Z4160 u39 39) u103 103),(R Z7324 u104 104),(R (R Z4160 u39 39) u103 103),(R (R Z4160 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4466 u26 26),(R (R Z7660 u88 88) u104 104),(R u65 Z66 65)⟩,⟨Z1186,(R (R (R (R Z5355 u20 20) u27 27) u39 39) u103 103),Z1186,Z1186⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z5737 u32 32),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6656 u118 118),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z291,Z5071,(R (R Z7808 u104 104) u118 118),Z291⟩,⟨(R u93 Z1498 93),(R Z5445 u27 27),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2471 80),(R Z5998 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3455,Z6852,Z3455,Z3455⟩⟩,⟨⟨(R Z561 u76 76),Z5164,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1822,(R Z5533 u32 32),Z1822,Z1822⟩,⟨Z2660,(R Z6204 u104 104),Z2660,Z2660⟩,⟨Z3767,(R Z7130 u98 98),Z3767,Z3767⟩⟩,⟨⟨Z930,(R Z5252 u27 27),Z930,Z930⟩,⟨(R u109 Z2121 109),(R Z5637 u26 26),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2887 u104 104) u118 118),(R Z6458 u88 88),(R (R Z2887 u104 104) u118 118),(R (R Z2887 u104 104) u118 118)⟩,⟨Z4248,(R Z7370 u104 104),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4536 u32 32),(R (R Z7684 u64 64) u88 88),(R u65 Z116 65)⟩,⟨Z1254,(R Z5375 u20 20),Z1254,Z1254⟩,⟨(R u109 Z2321 109),Z5770,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3243,(R Z6708 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z340,Z5093,(R Z7839 u64 64),Z340⟩,⟨Z1553,(R (R Z5465 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u113 Z2511 113),Z6040,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3506,(R Z6876 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5194 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1838,(R (R Z5560 u39 39) u103 103),Z1838,Z1838⟩,⟨(R u113 Z2720 113),Z6260,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3825,(R Z7169 u64 64),Z3825,Z3825⟩⟩,⟨⟨Z979,Z5281,Z979,Z979⟩,⟨Z2178,(R (R Z5658 u27 27) u32 32),Z2178,Z2178⟩,⟨Z2952,(R (R Z6540 u98 98) u104 104),Z2952,Z2952⟩,⟨(R Z4306 u20 20),(R (R Z7511 u64 64) u88 88),(R Z4306 u20 20),(R Z4306 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4362,(R Z7571 u88 88),(R u65 Z19 65)⟩,⟨Z1065,(R Z5313 u20 20),Z1065,Z1065⟩,⟨Z2225,(R Z5688 u27 27),Z2225,Z2225⟩,⟨Z3011,(R Z6584 u118 118),Z3011,Z3011⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4631 u39 39) u103 103),(R (R Z7758 u64 64) u98 98),(R Z191 u76 76)⟩,⟨Z1402,(R Z5403 u20 20),Z1402,Z1402⟩,⟨(R u109 Z2359 109),(R (R Z5824 u39 39) u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3315 u124 124),(R Z6774 u118 118),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u12 Z472 12),(R Z5121 u26 26),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5498,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),Z6092,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3644,(R Z7001 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5218,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1934,(R (R Z5599 u26 26) u32 32),Z1934,Z1934⟩,⟨Z2815,Z6374,Z2815,Z2815⟩,⟨(R Z3910 u20 20),(R Z7265 u104 104),(R Z3910 u20 20),(R Z3910 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4430 u26 26),(R Z7625 u118 118),(R u1 Z36 1)⟩,⟨(R (R Z1143 u88 88) u118 118),(R Z5339 u20 20),(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z2253,(R Z5723 u32 32),Z2253,Z2253⟩,⟨(R u60 (R u28 Z3061 28) 60),(R Z6620 u104 104),(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨(R u72 Z275 72),(R Z5057 u20 20),(R (R Z7790 u64 64) u118 118),(R u72 Z275 72)⟩,⟨(R u93 Z1486 93),Z5430,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2411 109),Z5954,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3353,(R (R Z6828 u64 64) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z517 12),(R Z5141 u32 32),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R Z1791 u39 39),(R Z5519 u26 26),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2603 113),Z6156,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3716,Z7061,Z3716,Z3716⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R Z5238 u26 26),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z2044,(R Z5621 u26 26),Z2044,Z2044⟩,⟨Z2844,(R Z6420 u104 104),Z2844,Z2844⟩,⟨Z4184,(R Z7339 u88 88),Z4184,Z4184⟩⟩⟩,⟨⟨⟨Z88,(R Z4480 u27 27),(R (R Z7664 u88 88) u104 104),Z88⟩,⟨(R Z1195 u88 88),(R (R Z5359 u20 20) u27 27),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2298 45),(R Z5745 u32 32),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3182 u64 64),(R Z6672 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z300,(R (R Z5077 u20 20) u32 32),(R Z7813 u104 104),Z300⟩,⟨(R u29 Z1509 29),(R Z5449 u27 27),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2480 80),(R Z6010 u118 118),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3462,(R Z6857 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z5168 u39 39) u103 103),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1826,(R Z5538 u32 32),Z1826,Z1826⟩,⟨Z2667,(R Z6214 u118 118),Z2667,Z2667⟩,⟨Z3774,Z7138,Z3774,Z3774⟩⟩,⟨⟨Z934,(R Z5257 u27 27),Z934,Z934⟩,⟨Z2146,(R Z5642 u26 26),Z2146,Z2146⟩,⟨(R (R (R Z2892 u88 88) u104 104) u118 118),(R Z6468 u88 88),(R (R (R Z2892 u88 88) u104 104) u118 118),(R (R (R Z2892 u88 88) u104 104) u118 118)⟩,⟨(R (R Z4262 u20 20) u26 26),Z7377,(R (R Z4262 u20 20) u26 26),(R (R Z4262 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4556,(R (R Z7736 u98 98) u118 118),(R u65 Z126 65)⟩,⟨(R u93 Z1287 93),(R Z5381 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2325 109),(R (R Z5795 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3260,(R Z6723 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5098,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1580 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),(R Z6054 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3545,(R Z6907 u98 98),Z3545,Z3545⟩⟩,⟨⟨Z671,(R (R (R Z5200 u20 20) u39 39) u103 103),Z671,Z671⟩,⟨Z1864,(R (R Z5565 u39 39) u103 103),Z1864,Z1864⟩,⟨Z2742,(R Z6274 u118 118),Z2742,Z2742⟩,⟨Z3859,(R Z7183 u118 118),Z3859,Z3859⟩⟩,⟨⟨Z983,(R (R Z5286 u39 39) u103 103),Z983,Z983⟩,⟨(R Z2186 u98 98),(R (R (R Z5664 u27 27) u39 39) u103 103),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2979,(R Z6548 u98 98),Z2979,Z2979⟩,⟨Z4316,(R (R Z7530 u64 64) u98 98),Z4316,Z4316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4373 u27 27),(R Z7590 u98 98),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),(R Z5318 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2237,(R Z5693 u27 27),Z2237,Z2237⟩,⟨Z3042,Z6592,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4648 u39 39) u103 103),(R Z7770 u104 104),(R u65 Z226 65)⟩,⟨(R Z1407 u92 92),(R Z5410 u20 20),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2363 109),(R (R Z5830 u39 39) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3319,(R Z6798 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z502,(R Z5126 u26 26),Z502,Z502⟩,⟨Z1723,Z5504,Z1723,Z1723⟩,⟨Z2575,Z6114,Z2575,Z2575⟩,⟨Z3665,(R Z7009 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5223 u27 27),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1943,(R (R Z5603 u26 26) u32 32),Z1943,Z1943⟩,⟨Z2822,(R Z6384 u118 118),Z2822,Z2822⟩,⟨Z4132,(R Z7277 u64 64),Z4132,Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4440 u26 26) u39 39) u103 103),(R (R Z7645 u88 88) u98 98),(R u1 Z41 1)⟩,⟨(R (R Z1147 u88 88) u118 118),(R (R Z5343 u20 20) u26 26),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨(R u12 Z2260 12),(R (R (R Z5727 u32 32) u39 39) u103 103),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u60 (R u28 Z3068 28) 60),Z6632,(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩⟩,⟨⟨Z282,(R Z5061 u27 27),(R Z7799 u104 104),Z282⟩,⟨(R u93 Z1490 93),(R (R (R Z5435 u26 26) u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z5976,Z2435,Z2435⟩,⟨Z3375,(R Z6842 u98 98),Z3375,Z3375⟩⟩,⟨⟨Z551,(R Z5147 u32 32),Z551,Z551⟩,⟨(R Z1813 u103 103),(R Z5523 u27 27),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2613 113),Z6172,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3756,(R Z7099 u104 104),Z3756,Z3756⟩⟩,⟨⟨Z921,(R Z5242 u26 26),Z921,Z921⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R (R Z5626 u26 26) u39 39) u103 103),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2852,(R Z6432 u118 118),Z2852,Z2852⟩,⟨Z4200,(R (R Z7354 u98 98) u104 104),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4512 u27 27),(R Z7671 u88 88),(R u1 Z92 1)⟩,⟨(R Z1199 u88 88),(R (R Z5366 u20 20) u32 32),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2313 109),(R (R Z5753 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3207,(R Z6682 u118 118),Z3207,Z3207⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5083 u20 20),Z7819,(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1529 93),(R Z5455 u32 32),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2495 49),Z6020,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3489,(R Z6861 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5177,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1830,Z5544,Z1830,Z1830⟩,⟨(R Z2676 u124 124),Z6228,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3800,(R (R Z7147 u104 104) u118 118),Z3800,Z3800⟩⟩,⟨⟨(R Z959 u20 20),(R Z5262 u32 32),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2158,(R Z5648 u26 26),Z2158,Z2158⟩,⟨(R u113 Z2921 113),(R (R Z6476 u88 88) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨(R Z4276 u20 20),(R Z7387 u64 64),(R Z4276 u20 20),(R Z4276 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4584,(R (R Z7741 u98 98) u104 104),(R u65 Z130 65)⟩,⟨Z1341,(R Z5385 u20 20),Z1341,Z1341⟩,⟨(R u45 Z2330 45),Z5803,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3293,(R Z6747 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z406,(R Z5104 u32 32),Z406,Z406⟩,⟨(R u93 Z1591 93),Z5479,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),Z6066,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3561,Z6950,Z3561,Z3561⟩⟩,⟨⟨(R u80 Z708 80),(R Z5206 u20 20),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1868 u98 98),Z5573,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2750,Z6288,Z2750,Z2750⟩,⟨Z3868,(R Z7219 u104 104),Z3868,Z3868⟩⟩,⟨⟨Z988,(R (R Z5291 u39 39) u103 103),Z988,Z988⟩,⟨Z2197,(R (R (R Z5672 u27 27) u39 39) u103 103),Z2197,Z2197⟩,⟨Z2991,(R Z6556 u98 98),Z2991,Z2991⟩,⟨(R Z4324 u27 27),(R Z7538 u64 64),(R Z4324 u27 27),(R Z4324 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4389 u39 39) u103 103),(R Z7605 u104 104),(R u65 Z27 65)⟩,⟨Z1095,(R Z5325 u20 20),Z1095,Z1095⟩,⟨Z2241,(R Z5700 u27 27),Z2241,Z2241⟩,⟨(R Z3046 u124 124),(R Z6602 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z244,Z4676,(R Z7774 u104 104),Z244⟩,⟨(R Z1411 u92 92),(R Z5418 u26 26),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2382,(R (R Z5837 u39 39) u103 103),Z2382,Z2382⟩,⟨Z3328,Z6809,Z3328,Z3328⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z5130 u27 27) u39 39) u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1734,(R (R Z5510 u26 26) u32 32),Z1734,Z1734⟩,⟨(R u49 Z2579 49),(R Z6124 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3690,Z7016,Z3690,Z3690⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5228,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z5608 u26 26),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨Z2835,Z6396,Z2835,Z2835⟩,⟨(R Z4148 u32 32),(R Z7312 u104 104),(R Z4148 u32 32),(R Z4148 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4450 u26 26),(R Z7653 u88 88),(R u1 Z45 1)⟩,⟨Z1158,(R (R Z5350 u20 20) u26 26),Z1158,Z1158⟩,⟨Z2270,(R Z5732 u32 32),Z2270,Z2270⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6648,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u72 Z287 72),Z5066,(R (R Z7803 u104 104) u118 118),(R u72 Z287 72)⟩,⟨(R u93 Z1494 93),(R Z5439 u26 26),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5990 u98 98),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3434,(R Z6848 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z557,Z5158,Z557,Z557⟩,⟨Z1818,(R Z5527 u27 27),Z1818,Z1818⟩,⟨(R u113 Z2617 113),(R Z6194 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3761,(R Z7111 u88 88),Z3761,Z3761⟩⟩,⟨⟨Z925,(R (R Z5247 u27 27) u32 32),Z925,Z925⟩,⟨Z2107,(R (R (R Z5631 u26 26) u39 39) u103 103),Z2107,Z2107⟩,⟨(R Z2861 u64 64),Z6444,(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨(R (R Z4223 u39 39) u103 103),(R Z7362 u104 104),(R (R Z4223 u39 39) u103 103),(R (R Z4223 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4523 u32 32) u39 39) u103 103),(R (R Z7677 u64 64) u88 88),(R u1 Z102 1)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5371 u20 20) u32 32),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u109 Z2317 109),(R (R Z5762 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3232 u64 64),Z6692,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u72 Z329 72),Z5088,(R Z7832 u64 64),(R u72 Z329 72)⟩,⟨(R u93 Z1533 93),(R Z5460 u32 32),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),Z6032,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3498,Z6865,Z3498,Z3498⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5188,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1834,Z5555,Z1834,Z1834⟩,⟨(R Z2680 u124 124),Z6244,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3816,Z7154,Z3816,Z3816⟩⟩,⟨⟨Z968,(R (R Z5269 u39 39) u103 103),Z968,Z968⟩,⟨Z2166,(R (R Z5654 u27 27) u32 32),Z2166,Z2166⟩,⟨(R u113 Z2939 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨(R Z4288 u20 20),Z7494,(R Z4288 u20 20),(R Z4288 u20 20)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4602,(R (R Z7745 u98 98) u104 104),(R u12 Z156 12)⟩,⟨(R Z1354 u92 92),(R (R (R Z5390 u20 20) u39 39) u103 103),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2335 45),Z5809,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3300,Z6755,Z3300,Z3300⟩⟩,⟨⟨(R u65 Z434 65),Z5109,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1595 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),Z6074,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3613,(R Z6973 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R Z747 u16 16),(R Z5210 u27 27),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u45 Z1880 45),Z5586,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2755,(R Z6354 u88 88),Z2755,Z2755⟩,⟨Z3876,(R Z7248 u98 98),Z3876,Z3876⟩⟩,⟨⟨Z1031,Z5297,Z1031,Z1031⟩,⟨Z2209,(R Z5678 u27 27),Z2209,Z2209⟩,⟨(R Z2995 u124 124),(R (R Z6568 u64 64) u98 98),(R Z2995 u124 124),(R Z2995 u124 124)⟩,⟨Z4336,(R Z7542 u104 104),Z4336,Z4336⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4350,Z7548,(R u1 Z8 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5308,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2222,(R (R (R Z5683 u27 27) u39 39) u103 103),Z2222,Z2222⟩,⟨(R u60 Z3004 60),Z6578,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z4624 u39 39) u103 103),(R Z7750 u98 98),(R u72 Z179 72)⟩,⟨(R Z1359 u92 92),(R Z5398 u20 20),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2356 109),(R (R Z5819 u39 39) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3311 u124 124),(R Z6767 u88 88),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z459,(R (R Z5116 u26 26) u32 32),Z459,Z459⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5492,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6084 u118 118),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3639,(R (R Z6993 u98 98) u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5215,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1920 u103 103),(R (R Z5593 u26 26) u27 27),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2805,Z6368,Z2805,Z2805⟩,⟨Z3881,(R (R Z7256 u64 64) u98 98),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4420,Z7612,(R u65 Z32 65)⟩,⟨Z1117,(R (R (R Z5332 u20 20) u39 39) u103 103),Z1117,Z1117⟩,⟨(R u60 Z2248 60),(R Z5718 u32 32),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3051,(R (R Z6612 u104 104) u118 118),Z3051,Z3051⟩⟩,⟨⟨Z267,Z4716,(R Z7781 u64 64),Z267⟩,⟨(R u29 Z1483 29),Z5425,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),Z5859,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3341,(R Z6820 u88 88),Z3341,Z3341⟩⟩,⟨⟨Z512,(R Z5137 u27 27),Z512,Z512⟩,⟨(R Z1787 u39 39),(R Z5515 u26 26),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2590 49),Z6148,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3706,(R (R Z7030 u64 64) u118 118),Z3706,Z3706⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5234,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),(R Z5618 u26 26),(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨Z2840,(R Z6412 u98 98),Z2840,Z2840⟩,⟨Z4164,Z7328,Z4164,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4468 u26 26),(R (R Z7661 u88 88) u104 104),(R u65 Z67 65)⟩,⟨Z1187,(R (R Z5356 u20 20) u27 27),Z1187,Z1187⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5739 u32 32),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3158,Z6660,Z3158,Z3158⟩⟩,⟨⟨Z292,Z5072,(R (R Z7809 u104 104) u118 118),Z292⟩,⟨(R u93 Z1499 93),(R (R (R Z5446 u27 27) u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2473,(R Z6000 u104 104),Z2473,Z2473⟩,⟨Z3456,Z6853,Z3456,Z3456⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5165 u39 39) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1823,(R (R (R Z5534 u32 32) u39 39) u103 103),Z1823,Z1823⟩,⟨Z2661,Z6206,Z2661,Z2661⟩,⟨Z3769,(R Z7131 u98 98),Z3769,Z3769⟩⟩,⟨⟨Z931,(R Z5253 u27 27),Z931,Z931⟩,⟨(R u109 Z2122 109),(R Z5638 u26 26),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z2889 u88 88) u104 104) u118 118),(R Z6460 u88 88),(R (R (R Z2889 u88 88) u104 104) u118 118),(R (R (R Z2889 u88 88) u104 104) u118 118)⟩,⟨Z4252,(R Z7371 u104 104),Z4252,Z4252⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4540 u32 32),(R (R Z7733 u98 98) u104 104),(R u65 Z117 65)⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5377 u20 20),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u109 Z2322 109),Z5774,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3245,(R Z6712 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z343,(R (R Z5094 u39 39) u103 103),(R Z7844 u118 118),Z343⟩,⟨(R u29 Z1567 29),Z5468,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),Z6046,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3521,(R (R Z6877 u64 64) u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5196 u20 20) u27 27),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1852,(R (R Z5561 u39 39) u103 103),Z1852,Z1852⟩,⟨(R u113 Z2726 113),(R Z6264 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3829,(R Z7176 u88 88),Z3829,Z3829⟩⟩,⟨⟨Z980,Z5283,Z980,Z980⟩,⟨(R Z2183 u98 98),(R (R Z5659 u27 27) u32 32),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u60 Z2957 60),(R Z6542 u98 98),(R u60 Z2957 60),(R u60 Z2957 60)⟩,⟨(R Z4308 u20 20),(R Z7522 u98 98),(R Z4308 u20 20),(R Z4308 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4364,(R (R Z7577 u64 64) u88 88),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),(R (R Z5314 u20 20) u26 26),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2230,(R Z5689 u27 27),Z2230,Z2230⟩,⟨Z3037,Z6586,Z3037,Z3037⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4632 u39 39) u103 103),(R (R Z7761 u98 98) u118 118),(R u1 Z195 1)⟩,⟨Z1403,(R Z5406 u20 20),Z1403,Z1403⟩,⟨(R u109 Z2360 109),(R (R Z5826 u39 39) u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3316 u124 124),Z6777,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z491,(R Z5122 u26 26),Z491,Z491⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5499,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),Z6094,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3645,Z7002,Z3645,Z3645⟩⟩,⟨⟨(R u80 Z813 80),Z5220,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1936,(R (R (R (R Z5600 u26 26) u32 32) u39 39) u103 103),Z1936,Z1936⟩,⟨Z2817,Z6376,Z2817,Z2817⟩,⟨Z4124,(R Z7266 u104 104),Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4432 u26 26),(R Z7629 u64 64),(R u1 Z38 1)⟩,⟨(R (R Z1144 u88 88) u118 118),(R (R (R Z5340 u20 20) u26 26) u27 27),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨(R u60 Z2254 60),(R Z5724 u32 32),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 (R u28 Z3062 28) 60),(R Z6624 u104 104),(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩⟩,⟨⟨(R u72 Z276 72),Z5058,(R Z7796 u64 64),(R u72 Z276 72)⟩,⟨(R u93 Z1487 93),(R (R Z5432 u26 26) u32 32),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),Z5960,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3357,(R Z6839 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u12 Z519 12),(R Z5142 u32 32),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1799,(R Z5520 u26 26),Z1799,Z1799⟩,⟨(R u113 Z2604 113),Z6160,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3719,Z7064,Z3719,Z3719⟩⟩,⟨⟨(R Z906 u20 20),(R (R (R Z5239 u26 26) u39 39) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2047,(R Z5623 u26 26),Z2047,Z2047⟩,⟨Z2846,Z6424,Z2846,Z2846⟩,⟨Z4188,(R Z7341 u88 88),Z4188,Z4188⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4481 u27 27) u39 39) u103 103),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u1 Z89 1)⟩,⟨(R Z1196 u88 88),(R (R Z5361 u20 20) u27 27),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2299 45),(R Z5748 u32 32),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3196,(R Z6674 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z314,(R Z5078 u20 20),(R (R Z7814 u64 64) u104 104),Z314⟩,⟨(R u29 Z1510 29),(R Z5450 u27 27),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2482 u104 104),(R Z6012 u118 118),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3463,(R (R Z6858 u104 104) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5170 u39 39) u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1827,(R Z5540 u32 32),Z1827,Z1827⟩,⟨Z2670,(R Z6216 u118 118),Z2670,Z2670⟩,⟨Z3793,(R Z7144 u64 64),Z3793,Z3793⟩⟩,⟨⟨Z936,(R Z5259 u32 32),Z936,Z936⟩,⟨Z2150,(R Z5643 u26 26),Z2150,Z2150⟩,⟨Z2893,(R Z6470 u88 88),Z2893,Z2893⟩,⟨(R (R Z4268 u20 20) u27 27),Z7379,(R (R Z4268 u20 20) u27 27),(R (R Z4268 u20 20) u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4558 u39 39) u103 103),(R Z7737 u98 98),(R u65 Z127 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z5382 u20 20) u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2326 109),Z5796,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3261,(R Z6738 u98 98),Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5101,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1581 93),Z5475,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),(R Z6056 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3546,(R Z6916 u64 64),Z3546,Z3546⟩⟩,⟨⟨(R Z693 u16 16),(R Z5201 u20 20),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1865 u98 98) u104 104),Z5568,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2743,(R Z6276 u118 118),Z2743,Z2743⟩,⟨Z3860,(R Z7187 u64 64),Z3860,Z3860⟩⟩,⟨⟨Z984,(R (R Z5287 u39 39) u103 103),Z984,Z984⟩,⟨(R Z2187 u98 98),(R Z5666 u27 27),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2982,(R (R Z6550 u98 98) u118 118),Z2982,Z2982⟩,⟨(R Z4317 u26 26),(R Z7531 u104 104),(R Z4317 u26 26),(R Z4317 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4376 u27 27),(R Z7591 u98 98),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),(R Z5320 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2238,(R Z5694 u27 27),Z2238,Z2238⟩,⟨Z3043,Z6596,Z3043,Z3043⟩⟩,⟨⟨(R u65 Z227 65),Z4656,(R (R Z7771 u104 104) u118 118),(R u65 Z227 65)⟩,⟨(R Z1408 u92 92),(R Z5411 u20 20),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2364 109),(R (R Z5831 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3321,Z6799,Z3321,Z3321⟩⟩,⟨⟨Z503,(R (R Z5127 u27 27) u32 32),Z503,Z503⟩,⟨Z1729,Z5505,Z1729,Z1729⟩,⟨(R u49 Z2576 49),Z6116,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3675,(R Z7010 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5224 u32 32),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1945,(R (R Z5604 u26 26) u32 32),Z1945,Z1945⟩,⟨Z2828,Z6386,Z2828,Z2828⟩,⟨Z4136,(R Z7282 u64 64),Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4444 u26 26),(R (R Z7648 u88 88) u98 98),(R u1 Z42 1)⟩,⟨Z1148,(R (R (R (R Z5344 u20 20) u26 26) u39 39) u103 103),Z1148,Z1148⟩,⟨(R u60 (R u12 Z2261 12) 60),(R (R (R Z5728 u32 32) u39 39) u103 103),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 (R u28 Z3072 28) 60),(R Z6636 u118 118),(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩⟩,⟨⟨(R u72 Z284 72),(R Z5062 u32 32),(R Z7800 u104 104),(R u72 Z284 72)⟩,⟨(R u93 Z1491 93),(R Z5436 u26 26),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2456 u64 64),Z5980,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3378,(R (R Z6843 u98 98) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z554,Z5150,Z554,Z554⟩,⟨(R Z1814 u103 103),(R (R (R Z5524 u27 27) u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2614 113),Z6184,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3758,Z7100,Z3758,Z3758⟩⟩,⟨⟨Z922,(R Z5243 u26 26),Z922,Z922⟩,⟨(R Z2056 u8 8),(R (R (R Z5627 u26 26) u39 39) u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2853,Z6434,Z2853,Z2853⟩,⟨(R Z4202 u26 26),(R Z7356 u98 98),(R Z4202 u26 26),(R Z4202 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4520 u32 32),(R (R Z7672 u64 64) u88 88),(R u1 Z99 1)⟩,⟨Z1200,(R (R Z5367 u20 20) u32 32),Z1200,Z1200⟩,⟨(R u109 Z2314 109),Z5754,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3208 u118 118),(R Z6684 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z5084 u20 20),(R Z7822 u64 64),(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1530 93),(R (R (R Z5456 u32 32) u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2498 49),Z6024,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3491,(R (R Z6862 u64 64) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5179,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1831,Z5547,Z1831,Z1831⟩,⟨Z2677,(R Z6230 u64 64),Z2677,Z2677⟩,⟨Z3810,(R Z7148 u104 104),Z3810,Z3810⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z5264 u32 32),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z2159,(R Z5649 u26 26),Z2159,Z2159⟩,⟨(R u113 Z2927 113),(R Z6480 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨(R Z4277 u20 20),(R Z7390 u118 118),(R Z4277 u20 20),(R Z4277 u20 20)⟩⟩⟩,⟨⟨⟨Z139,Z4588,(R (R Z7742 u98 98) u104 104),Z139⟩,⟨Z1342,(R Z5386 u20 20),Z1342,Z1342⟩,⟨(R u45 Z2331 45),Z5805,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3294,Z6748,Z3294,Z3294⟩⟩,⟨⟨(R u1 Z408 1),Z5106,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1592 93),Z5480,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),Z6068,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3589,(R Z6951 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z722,(R Z5207 u20 20),Z722,Z722⟩,⟨(R Z1869 u104 104),Z5575,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2751,(R Z6290 u64 64),Z2751,Z2751⟩,⟨Z3873,(R (R Z7228 u88 88) u98 98),Z3873,Z3873⟩⟩,⟨⟨Z1018,Z5292,Z1018,Z1018⟩,⟨Z2198,(R Z5674 u27 27),Z2198,Z2198⟩,⟨Z2992,(R Z6560 u98 98),Z2992,Z2992⟩,⟨(R Z4328 u32 32),(R Z7539 u104 104),(R Z4328 u32 32),(R Z4328 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4392 u39 39) u103 103),(R Z7606 u104 104),(R u65 Z28 65)⟩,⟨Z1107,(R Z5326 u20 20),Z1107,Z1107⟩,⟨Z2242,(R Z5703 u27 27),Z2242,Z2242⟩,⟨(R Z3047 u124 124),(R Z6604 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z247,Z4688,(R (R Z7775 u64 64) u104 104),Z247⟩,⟨Z1412,(R Z5419 u27 27),Z1412,Z1412⟩,⟨(R u45 Z2383 45),Z5838,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3331,(R Z6810 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R Z507 u76 76),(R Z5131 u27 27),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1735,(R Z5511 u26 26),Z1735,Z1735⟩,⟨(R u49 Z2586 49),(R Z6132 u98 98),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3691,(R Z7017 u118 118),Z3691,Z3691⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5229,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R (R Z5609 u26 26) u39 39) u103 103),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R Z2836 u103 103),(R Z6398 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z4152,Z7318,Z4152,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4452 u26 26),(R (R Z7655 u88 88) u118 118),(R u65 Z62 65)⟩,⟨Z1164,(R (R (R Z5352 u20 20) u27 27) u32 32),Z1164,Z1164⟩,⟨Z2273,(R Z5733 u32 32),Z2273,Z2273⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6650 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u72 Z288 72),Z5067,(R Z7804 u104 104),(R u72 Z288 72)⟩,⟨(R u93 Z1495 93),(R Z5441 u26 26),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5992 u98 98),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3451,Z6849,Z3451,Z3451⟩⟩,⟨⟨Z558,Z5159,Z558,Z558⟩,⟨Z1819,(R Z5528 u27 27),Z1819,Z1819⟩,⟨Z2628,(R Z6196 u98 98),Z2628,Z2628⟩,⟨Z3762,(R (R Z7117 u64 64) u88 88),Z3762,Z3762⟩⟩,⟨⟨Z926,(R Z5249 u27 27),Z926,Z926⟩,⟨(R u109 Z2110 109),(R Z5632 u26 26),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2864 u64 64),(R Z6448 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩,⟨(R (R Z4224 u39 39) u103 103),Z7363,(R (R Z4224 u39 39) u103 103),(R (R Z4224 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4524 u32 32) u39 39) u103 103),(R (R Z7678 u88 88) u118 118),(R u1 Z103 1)⟩,⟨(R (R Z1225 u8 8) u32 32),(R (R Z5372 u20 20) u32 32),(R (R Z1225 u8 8) u32 32),(R (R Z1225 u8 8) u32 32)⟩,⟨(R u109 Z2318 109),(R (R Z5763 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3234 u64 64),Z6696,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u72 Z331 72),(R Z5089 u26 26),(R Z7833 u118 118),(R u72 Z331 72)⟩,⟨(R u93 Z1534 93),(R Z5462 u32 32),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2508 113),Z6034,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3500,Z6866,Z3500,Z3500⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5189,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1835,Z5557,Z1835,Z1835⟩,⟨Z2681,(R Z6248 u88 88),Z2681,Z2681⟩,⟨Z3818,(R Z7157 u64 64),Z3818,Z3818⟩⟩,⟨⟨Z969,(R (R Z5277 u39 39) u103 103),Z969,Z969⟩,⟨Z2172,(R (R (R (R Z5655 u27 27) u32 32) u39 39) u103 103),Z2172,Z2172⟩,⟨Z2942,(R Z6534 u98 98),Z2942,Z2942⟩,⟨(R Z4294 u20 20),(R Z7503 u88 88),(R Z4294 u20 20),(R Z4294 u20 20)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4604,(R (R Z7746 u98 98) u104 104),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1355 u92 92),(R (R (R Z5391 u20 20) u39 39) u103 103),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2336 45),Z5812,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3304,(R Z6756 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u65 Z441 65),Z5111,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1604,(R (R Z5484 u39 39) u103 103),Z1604,Z1604⟩,⟨(R u49 Z2526 49),Z6076,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3620,(R (R Z6974 u88 88) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R Z748 u16 16),(R Z5211 u32 32),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1894 u39 39),(R (R (R Z5587 u26 26) u27 27) u32 32),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2757,(R Z6356 u88 88),Z2757,Z2757⟩,⟨Z3877,(R (R Z7249 u98 98) u104 104),Z3877,Z3877⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5299,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2211,(R Z5679 u27 27),Z2211,Z2211⟩,⟨(R Z2996 u124 124),(R Z6570 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩,⟨(R (R Z4337 u39 39) u103 103),(R Z7543 u104 104),(R (R Z4337 u39 39) u103 103),(R (R Z4337 u39 39) u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4352,(R Z7559 u118 118),(R u1 Z11 1)⟩,⟨Z1042,Z5309,Z1042,Z1042⟩,⟨Z2223,(R (R (R Z5685 u27 27) u39 39) u103 103),Z2223,Z2223⟩,⟨(R u60 Z3005 60),Z6580,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4625 u39 39) u103 103),(R Z7751 u98 98),(R u72 Z180 72)⟩,⟨Z1400,(R Z5399 u20 20),Z1400,Z1400⟩,⟨(R u109 Z2357 109),(R (R Z5822 u39 39) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3312 u124 124),(R Z6771 u104 104),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u12 Z460 12),(R Z5118 u26 26),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5493,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z6086,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3641,(R Z6994 u98 98),Z3641,Z3641⟩⟩,⟨⟨(R u80 Z806 80),Z5216,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1924,(R (R Z5596 u26 26) u27 27),Z1924,Z1924⟩,⟨Z2809,(R Z6370 u104 104),Z2809,Z2809⟩,⟨Z3882,(R Z7257 u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4422 u26 26) u27 27),Z7614,(R u65 Z34 65)⟩,⟨Z1119,(R Z5335 u20 20),Z1119,Z1119⟩,⟨(R u12 Z2249 12),(R Z5719 u32 32),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 Z3055 60),(R Z6614 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z269 u8 8),Z4720,(R Z7786 u64 64),(R Z269 u8 8)⟩,⟨(R u93 Z1484 93),Z5426,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2398 45),Z5862,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3351,(R (R Z6821 u88 88) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z513 12),(R Z5139 u32 32),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R Z1788 u39 39),(R Z5516 u26 26),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),(R Z6150 u118 118),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3708,Z7055,Z3708,Z3708⟩⟩,⟨⟨Z883,(R (R Z5235 u26 26) u27 27),Z883,Z883⟩,⟨Z2041,(R Z5619 u26 26),Z2041,Z2041⟩,⟨Z2841,Z6416,Z2841,Z2841⟩,⟨Z4168,(R Z7334 u88 88),Z4168,Z4168⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4476 u27 27),(R (R (R Z7662 u88 88) u104 104) u118 118),(R u65 Z69 65)⟩,⟨Z1190,(R (R Z5357 u20 20) u27 27),Z1190,Z1190⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5741 u32 32),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3179 u64 64),Z6664,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z293,(R Z5074 u20 20),(R (R Z7810 u104 104) u118 118),Z293⟩,⟨Z1500,(R Z5447 u27 27),Z1500,Z1500⟩,⟨(R u80 Z2474 80),Z6004,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3458,(R Z6855 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z5166 u39 39) u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1824,(R Z5535 u32 32),Z1824,Z1824⟩,⟨Z2664,Z6208,Z2664,Z2664⟩,⟨Z3771,(R (R Z7136 u64 64) u98 98),Z3771,Z3771⟩⟩,⟨⟨Z932,(R Z5254 u27 27),Z932,Z932⟩,⟨Z2133,(R Z5639 u26 26),Z2133,Z2133⟩,⟨(R (R (R Z2890 u88 88) u104 104) u118 118),(R (R Z6462 u88 88) u104 104),(R (R (R Z2890 u88 88) u104 104) u118 118),(R (R (R Z2890 u88 88) u104 104) u118 118)⟩,⟨(R Z4254 u20 20),(R (R Z7372 u104 104) u118 118),(R Z4254 u20 20),(R Z4254 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4548 u32 32),(R Z7734 u98 98),(R u65 Z118 65)⟩,⟨(R u93 Z1281 93),(R Z5378 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2323 109),(R (R Z5792 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3258,(R Z6721 u98 98),Z3258,Z3258⟩⟩,⟨⟨(R Z352 u103 103),Z5096,(R Z7846 u118 118),(R Z352 u103 103)⟩,⟨(R u29 Z1568 29),Z5471,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),Z6048,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,(R Z6883 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5197 u20 20) u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1853,(R (R Z5562 u39 39) u103 103),Z1853,Z1853⟩,⟨(R Z2731 u118 118),Z6268,(R Z2731 u118 118),(R Z2731 u118 118)⟩,⟨Z3830,(R Z7180 u104 104),Z3830,Z3830⟩⟩,⟨⟨Z981,Z5284,Z981,Z981⟩,⟨(R Z2184 u98 98),(R (R Z5661 u27 27) u32 32),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u60 Z2958 60),(R Z6544 u98 98),(R u60 Z2958 60),(R u60 Z2958 60)⟩,⟨(R Z4312 u20 20),(R (R Z7523 u98 98) u104 104),(R Z4312 u20 20),(R Z4312 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4368,(R Z7588 u98 98),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),(R (R Z5316 u20 20) u32 32),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2235,(R Z5691 u27 27),Z2235,Z2235⟩,⟨Z3038,Z6588,Z3038,Z3038⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4636 u39 39) u103 103),(R (R (R Z7762 u64 64) u98 98) u118 118),(R u1 Z207 1)⟩,⟨Z1404,(R Z5407 u20 20),Z1404,Z1404⟩,⟨(R u109 Z2361 109),(R (R Z5827 u39 39) u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3317,(R Z6778 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z492,(R Z5123 u26 26),Z492,Z492⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5501,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6098 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3649,(R Z7004 u118 118),Z3649,Z3649⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5221,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1937,(R (R Z5601 u26 26) u32 32),Z1937,Z1937⟩,⟨Z2818,Z6380,Z2818,Z2818⟩,⟨(R Z4126 u20 20),(R (R Z7271 u64 64) u104 104),(R Z4126 u20 20),(R Z4126 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4436 u26 26),(R (R Z7643 u88 88) u98 98),(R u1 Z39 1)⟩,⟨(R (R Z1145 u88 88) u118 118),(R (R (R Z5341 u20 20) u26 26) u32 32),(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨(R u12 Z2255 12),(R (R (R Z5725 u32 32) u39 39) u103 103),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u60 Z3066 60),(R (R Z6626 u64 64) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u72 Z277 72),Z5059,(R Z7797 u104 104),(R u72 Z277 72)⟩,⟨(R u93 Z1488 93),(R Z5433 u26 26),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),Z5964,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3359,(R (R Z6840 u98 98) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u12 Z521 12),(R Z5144 u32 32),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1800,(R (R Z5521 u27 27) u32 32),Z1800,Z1800⟩,⟨(R u113 Z2605 113),Z6164,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3733,(R Z7087 u104 104),Z3733,Z3733⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z5240 u26 26),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5624 u26 26),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2847,Z6428,Z2847,Z2847⟩,⟨(R Z4190 u20 20),(R (R Z7342 u64 64) u88 88),(R Z4190 u20 20),(R Z4190 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4492 u27 27),(R (R Z7668 u88 88) u118 118),(R u1 Z90 1)⟩,⟨(R Z1197 u88 88),(R (R Z5364 u20 20) u32 32),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2303 45),(R Z5749 u32 32),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3205 u118 118),(R Z6676 u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z317,(R (R (R Z5080 u20 20) u39 39) u103 103),(R (R Z7816 u64 64) u104 104),Z317⟩,⟨(R u93 Z1527 93),(R Z5452 u27 27),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),Z6014,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3465,(R Z6859 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z5171 u39 39) u103 103),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1828,(R Z5541 u32 32),Z1828,Z1828⟩,⟨Z2673,Z6218,Z2673,Z2673⟩,⟨Z3794,(R Z7145 u104 104),Z3794,Z3794⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R (R (R Z5260 u32 32) u39 39) u103 103),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z2151,(R Z5645 u26 26),Z2151,Z2151⟩,⟨(R u49 Z2895 49),(R Z6472 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨(R (R Z4270 u20 20) u32 32),Z7381,(R (R Z4270 u20 20) u32 32),(R (R Z4270 u20 20) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4560 u39 39) u103 103),(R Z7738 u98 98),(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),(R Z5383 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2328 109),Z5798,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,Z6739,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5102 u26 26),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1583 93),Z5476,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),(R Z6062 u98 98),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3547,Z6925,Z3547,Z3547⟩⟩,⟨⟨(R Z694 u16 16),(R Z5203 u20 20),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1866 u98 98) u104 104),Z5571,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2748,Z6280,Z2748,Z2748⟩,⟨Z3861,(R Z7207 u104 104),Z3861,Z3861⟩⟩,⟨⟨Z985,(R (R Z5288 u39 39) u103 103),Z985,Z985⟩,⟨(R Z2188 u98 98),(R Z5668 u27 27),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2989,(R (R Z6552 u98 98) u118 118),Z2989,Z2989⟩,⟨(R Z4318 u26 26),Z7532,(R Z4318 u26 26),(R Z4318 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4384,(R Z7597 u104 104),(R u65 Z25 65)⟩,⟨(R u93 Z1088 93),(R Z5322 u20 20),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2239,(R Z5696 u27 27),Z2239,Z2239⟩,⟨Z3044,(R Z6598 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u65 Z232 65),Z4660,(R Z7772 u104 104),(R u65 Z232 65)⟩,⟨(R Z1409 u92 92),(R Z5413 u20 20),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2365 109),(R (R Z5833 u39 39) u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3325,(R Z6805 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z504,(R Z5128 u27 27),Z504,Z504⟩,⟨Z1730,Z5508,Z1730,Z1730⟩,⟨(R u49 Z2577 49),Z6118,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3677,(R (R Z7011 u104 104) u118 118),Z3677,Z3677⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5226,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1947,(R (R Z5606 u26 26) u32 32),Z1947,Z1947⟩,⟨Z2831,Z6388,Z2831,Z2831⟩,⟨(R Z4138 u26 26),(R Z7285 u118 118),(R Z4138 u26 26),(R Z4138 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4445 u26 26),(R (R (R Z7651 u64 64) u88 88) u98 98),(R u1 Z43 1)⟩,⟨Z1154,(R (R Z5345 u20 20) u26 26),Z1154,Z1154⟩,⟨(R u60 (R u12 Z2262 12) 60),(R (R (R Z5730 u32 32) u39 39) u103 103),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6640,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u72 Z285 72),Z5064,(R Z7801 u104 104),(R u72 Z285 72)⟩,⟨(R u93 Z1492 93),(R Z5437 u26 26),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2457 u16 16),(R Z5982 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3385,(R Z6845 u98 98),Z3385,Z3385⟩⟩,⟨⟨Z555,Z5155,Z555,Z555⟩,⟨Z1815,(R Z5525 u27 27),Z1815,Z1815⟩,⟨(R u113 Z2615 113),(R Z6186 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3759,(R Z7106 u64 64),Z3759,Z3759⟩⟩,⟨⟨Z923,(R Z5245 u26 26),Z923,Z923⟩,⟨Z2083,(R (R (R Z5628 u26 26) u39 39) u103 103),Z2083,Z2083⟩,⟨Z2856,Z6436,Z2856,Z2856⟩,⟨(R Z4208 u27 27),(R (R Z7357 u98 98) u118 118),(R Z4208 u27 27),(R Z4208 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4521 u32 32) u39 39) u103 103),(R (R Z7673 u88 88) u118 118),(R u1 Z100 1)⟩,⟨Z1205,(R (R Z5368 u20 20) u32 32),Z1205,Z1205⟩,⟨(R u109 Z2315 109),Z5757,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3209 u118 118),(R (R Z6686 u64 64) u118 118),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z5086 u20 20),(R Z7825 u118 118),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1531 93),(R Z5457 u32 32),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),(R Z6028 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3495,Z6863,Z3495,Z3495⟩⟩,⟨⟨(R u12 Z580 12),Z5181,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1832,(R (R Z5551 u39 39) u103 103),Z1832,Z1832⟩,⟨(R Z2678 u124 124),(R Z6232 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3811,(R (R Z7151 u64 64) u104 104),Z3811,Z3811⟩⟩,⟨⟨(R Z962 u27 27),(R Z5266 u32 32),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z2162,(R Z5652 u26 26),Z2162,Z2162⟩,⟨(R u113 Z2933 113),(R Z6484 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R Z4280 u20 20),(R (R Z7391 u64 64) u118 118),(R Z4280 u20 20),(R Z4280 u20 20)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4592 u39 39) u103 103),(R (R (R Z7743 u98 98) u104 104) u118 118),Z141⟩,⟨Z1343,(R Z5388 u20 20),Z1343,Z1343⟩,⟨(R u45 Z2332 45),Z5806,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3298,(R Z6752 u88 88),Z3298,Z3298⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5107 u39 39) u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1593 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,(R Z6070 u104 104),Z2522,Z2522⟩,⟨Z3591,Z6952,Z3591,Z3591⟩⟩,⟨⟨Z724,Z5208,Z724,Z724⟩,⟨(R (R Z1870 u98 98) u104 104),Z5576,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2752,(R Z6292 u64 64),Z2752,Z2752⟩,⟨Z3874,(R Z7231 u88 88),Z3874,Z3874⟩⟩,⟨⟨Z1019,Z5294,Z1019,Z1019⟩,⟨Z2199,(R Z5675 u27 27),Z2199,Z2199⟩,⟨(R Z2993 u124 124),(R Z6564 u98 98),(R Z2993 u124 124),(R Z2993 u124 124)⟩,⟨Z4332,(R Z7540 u104 104),Z4332,Z4332⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4404,(R (R Z7607 u104 104) u118 118),(R u65 Z29 65)⟩,⟨Z1108,(R (R Z5327 u20 20) u26 26),Z1108,Z1108⟩,⟨Z2243,(R Z5707 u27 27),Z2243,Z2243⟩,⟨(R Z3048 u124 124),(R Z6606 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z256,Z4694,Z7776,Z256⟩,⟨(R u29 Z1468 29),(R Z5420 u32 32),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2385 45),Z5839,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3333,Z6811,Z3333,Z3333⟩⟩,⟨⟨(R Z508 u76 76),(R Z5132 u27 27),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1736,(R Z5512 u26 26),Z1736,Z1736⟩,⟨(R u49 Z2587 49),Z6136,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3696,(R Z7021 u64 64),Z3696,Z3696⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5230,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R Z5610 u26 26),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R Z2837 u103 103),(R Z6400 u64 64),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z4156,(R Z7320 u88 88),Z4156,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4456 u26 26),(R Z7658 u88 88),(R u65 Z63 65)⟩,⟨Z1167,(R (R Z5353 u20 20) u27 27),Z1167,Z1167⟩,⟨Z2279,(R Z5734 u32 32),Z2279,Z2279⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6652 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u72 Z289 72),Z5068,(R Z7806 u104 104),(R u72 Z289 72)⟩,⟨(R u93 Z1496 93),(R Z5442 u26 26),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5994,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3452,Z6850,Z3452,Z3452⟩⟩,⟨⟨(R Z559 u76 76),Z5161,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1820,(R Z5530 u27 27),Z1820,Z1820⟩,⟨(R u60 Z2645 60),Z6198,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3763,(R Z7128 u98 98),Z3763,Z3763⟩⟩,⟨⟨Z927,(R (R (R Z5250 u27 27) u39 39) u103 103),Z927,Z927⟩,⟨(R u109 Z2115 109),(R Z5633 u26 26),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2866 u64 64),(R (R Z6454 u88 88) u98 98),(R Z2866 u64 64),(R Z2866 u64 64)⟩,⟨Z4236,Z7364,Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4528 u32 32),(R (R Z7680 u88 88) u118 118),(R u1 Z104 1)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u32 32),(R Z5373 u20 20),(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨(R u109 Z2319 109),(R (R Z5764 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3235 u64 64),(R Z6700 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u72 Z332 72),(R Z5090 u27 27),(R Z7835 u118 118),(R u72 Z332 72)⟩,⟨(R u93 Z1535 93),(R Z5463 u32 32),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),Z6036,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3501,(R Z6868 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5192,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1836,Z5558,Z1836,Z1836⟩,⟨(R u49 Z2682 49),(R Z6254 u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3820,(R Z7162 u64 64),Z3820,Z3820⟩⟩,⟨⟨Z970,Z5278,Z970,Z970⟩,⟨Z2174,(R (R Z5656 u27 27) u32 32),Z2174,Z2174⟩,⟨Z2946,(R Z6536 u98 98),Z2946,Z2946⟩,⟨(R Z4296 u20 20),(R (R Z7504 u88 88) u104 104),(R Z4296 u20 20),(R Z4296 u20 20)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4608,(R (R (R Z7747 u64 64) u98 98) u104 104),(R u72 Z173 72)⟩,⟨(R Z1356 u92 92),(R (R (R Z5393 u20 20) u39 39) u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2337 45),Z5813,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3305,Z6757,Z3305,Z3305⟩⟩,⟨⟨(R u65 Z446 65),Z5113,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u80 Z1642 80),(R (R Z5486 u39 39) u103 103),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2527 49),Z6078,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3632,(R Z6975 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u80 Z755 80),Z5212,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u109 Z1905 109),(R (R Z5589 u26 26) u27 27),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,(R Z6362 u98 98),Z2787,Z2787⟩,⟨Z3878,(R Z7250 u98 98),Z3878,Z3878⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5301,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2212,(R (R (R Z5680 u27 27) u39 39) u103 103),Z2212,Z2212⟩,⟨(R Z2998 u124 124),(R Z6572 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩,⟨(R (R Z4340 u39 39) u103 103),(R Z7544 u104 104),(R (R Z4340 u39 39) u103 103),(R (R Z4340 u39 39) u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4356,(R (R Z7570 u88 88) u104 104),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),Z5312,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2224,(R (R (R Z5686 u27 27) u39 39) u103 103),Z2224,Z2224⟩,⟨(R u60 Z3007 60),(R Z6582 u118 118),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z4628 u39 39) u103 103),(R (R Z7753 u64 64) u98 98),(R u72 Z186 72)⟩,⟨Z1401,(R Z5401 u20 20),Z1401,Z1401⟩,⟨(R u109 Z2358 109),(R (R Z5823 u39 39) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3313 u124 124),Z6772,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u12 Z470 12),(R (R (R Z5119 u26 26) u39 39) u103 103),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5497,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6088,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3642,(R (R Z7000 u64 64) u98 98),Z3642,Z3642⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5217,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1931,(R (R Z5597 u26 26) u27 27),Z1931,Z1931⟩,⟨(R Z2810 u39 39),(R Z6372 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3885,Z7259,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4426 u26 26) u32 32),(R Z7617 u64 64),Z35⟩,⟨(R Z1142 u88 88),(R Z5338 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z5721 u32 32),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 (R u28 Z3056 28) 60),(R Z6616 u104 104),(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨(R Z270 u8 8),Z4732,(R Z7789 u118 118),(R Z270 u8 8)⟩,⟨(R u93 Z1485 93),Z5429,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),Z5864,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3352,(R Z6822 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z516 12),(R (R (R Z5140 u32 32) u39 39) u103 103),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1789,(R Z5517 u26 26),Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z6154,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3710,(R Z7056 u88 88),Z3710,Z3710⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R (R Z5236 u26 26) u32 32),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z2042,(R Z5620 u26 26),Z2042,Z2042⟩,⟨Z2843,(R Z6418 u104 104),Z2843,Z2843⟩,⟨Z4176,(R Z7336 u88 88),Z4176,Z4176⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4477 u27 27),(R (R Z7663 u88 88) u104 104),(R Z87 u98 98)⟩,⟨Z1193,(R (R Z5358 u20 20) u27 27),Z1193,Z1193⟩,⟨(R u45 Z2297 45),(R Z5742 u32 32),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3181 u64 64),Z6668,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z298,(R (R Z5075 u20 20) u26 26),(R (R (R Z7811 u64 64) u104 104) u118 118),Z298⟩,⟨(R u29 Z1508 29),(R Z5448 u27 27),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2477 80),Z6008,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3460,(R Z6856 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5167 u39 39) u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1825,(R Z5536 u32 32),Z1825,Z1825⟩,⟨Z2666,Z6212,Z2666,Z2666⟩,⟨Z3773,(R Z7137 u104 104),Z3773,Z3773⟩⟩,⟨⟨Z933,(R Z5256 u27 27),Z933,Z933⟩,⟨Z2136,(R Z5641 u26 26),Z2136,Z2136⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z6464 u88 88) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩,⟨(R Z4256 u20 20),(R (R Z7376 u64 64) u104 104),(R Z4256 u20 20),(R Z4256 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4552 u32 32),(R Z7735 u98 98),(R u65 Z125 65)⟩,⟨(R u93 Z1286 93),(R Z5380 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2324 109),(R (R Z5794 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3259,Z6722,Z3259,Z3259⟩⟩,⟨⟨(R u72 Z380 72),Z5097,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1569 29),Z5472,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2514 113),Z6050,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3536,(R Z6900 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5198 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1854,(R (R Z5564 u39 39) u103 103),Z1854,Z1854⟩,⟨Z2736,Z6272,Z2736,Z2736⟩,⟨Z3854,Z7181,Z3854,Z3854⟩⟩,⟨⟨Z982,(R (R Z5285 u39 39) u103 103),Z982,Z982⟩,⟨Z2185,(R (R Z5662 u27 27) u32 32),Z2185,Z2185⟩,⟨Z2978,(R Z6546 u98 98),Z2978,Z2978⟩,⟨Z4314,(R Z7524 u98 98),Z4314,Z4314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4369 u26 26),(R (R Z7589 u98 98) u104 104),(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),(R Z5317 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2236,(R Z5692 u27 27),Z2236,Z2236⟩,⟨Z3041,Z6590,Z3041,Z3041⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4644 u39 39) u103 103),(R Z7769 u104 104),(R u65 Z221 65)⟩,⟨Z1406,(R Z5408 u20 20),Z1406,Z1406⟩,⟨(R u109 Z2362 109),(R (R Z5828 u39 39) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3318,Z6797,Z3318,Z3318⟩⟩,⟨⟨Z495,(R Z5125 u26 26),Z495,Z495⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5502,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2574 u98 98) u118 118),Z6108,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3651,(R Z7008 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5222 u26 26),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1940,(R (R Z5602 u26 26) u32 32),Z1940,Z1940⟩,⟨Z2820,(R Z6382 u118 118),Z2820,Z2820⟩,⟨Z4130,Z7275,Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4437 u26 26) u39 39) u103 103),(R (R (R Z7644 u88 88) u98 98) u104 104),(R u1 Z40 1)⟩,⟨(R Z1146 u118 118),(R (R Z5342 u20 20) u26 26),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R (R (R Z5726 u32 32) u39 39) u103 103),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u60 (R u28 Z3067 28) 60),(R (R Z6628 u64 64) u104 104),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨Z281,(R Z5060 u26 26),(R (R Z7798 u104 104) u118 118),Z281⟩,⟨(R u93 Z1489 93),(R Z5434 u26 26),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2424 109),Z5974,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3372,(R Z6841 u98 98),Z3372,Z3372⟩⟩,⟨⟨Z550,(R Z5146 u32 32),Z550,Z550⟩,⟨(R Z1812 u103 103),(R Z5522 u27 27),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2612 113),(R Z6168 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3735,Z7088,Z3735,Z3735⟩⟩,⟨⟨Z920,(R Z5241 u26 26),Z920,Z920⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R (R Z5625 u26 26) u39 39) u103 103),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2850,(R Z6430 u118 118),Z2850,Z2850⟩,⟨Z4196,(R Z7353 u98 98),Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4506 u27 27),(R Z7669 u88 88),(R u1 Z91 1)⟩,⟨(R Z1198 u88 88),(R (R (R (R Z5365 u20 20) u32 32) u39 39) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2312 45),(R Z5752 u32 32),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3206 u118 118),(R Z6680 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z321 u8 8),(R Z5082 u20 20),(R (R Z7817 u64 64) u104 104),(R Z321 u8 8)⟩,⟨(R u93 Z1528 93),(R Z5453 u27 27),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2491 49),Z6016,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3488,(R Z6860 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u12 Z574 12),Z5176,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1829,(R (R Z5543 u39 39) u103 103),Z1829,Z1829⟩,⟨(R Z2675 u124 124),Z6220,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3799,(R Z7146 u104 104),Z3799,Z3799⟩⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R Z5261 u32 32),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z2156,(R Z5646 u26 26),Z2156,Z2156⟩,⟨(R u49 Z2901 49),(R (R Z6474 u88 88) u118 118),(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨(R Z4273 u20 20),(R Z7382 u64 64),(R Z4273 u20 20),(R Z4273 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4576,(R (R Z7740 u64 64) u98 98),(R u65 Z129 65)⟩,⟨Z1304,(R Z5384 u20 20),Z1304,Z1304⟩,⟨Z2329,Z5801,Z2329,Z2329⟩,⟨Z3292,Z6741,Z3292,Z3292⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z5103 u27 27),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1590 93),Z5477,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),(R Z6064 u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3559,(R Z6931 u64 64),Z3559,Z3559⟩⟩,⟨⟨(R Z695 u16 16),(R Z5204 u20 20),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5572,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2749,Z6284,Z2749,Z2749⟩,⟨Z3866,(R Z7217 u98 98),Z3866,Z3866⟩⟩,⟨⟨Z986,(R (R Z5290 u39 39) u103 103),Z986,Z986⟩,⟨Z2189,(R Z5671 u27 27),Z2189,Z2189⟩,⟨Z2990,(R Z6554 u98 98),Z2990,Z2990⟩,⟨(R Z4320 u26 26),(R Z7534 u118 118),(R Z4320 u26 26),(R Z4320 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4388,Z7598,(R u65 Z26 65)⟩,⟨Z1091,(R Z5323 u20 20),Z1091,Z1091⟩,⟨Z2240,(R Z5697 u27 27),Z2240,Z2240⟩,⟨Z3045,(R Z6600 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u65 Z239 65),Z4668,(R Z7773 u104 104),(R u65 Z239 65)⟩,⟨(R Z1410 u92 92),(R Z5414 u20 20),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2381,(R (R Z5834 u39 39) u103 103),Z2381,Z2381⟩,⟨Z3327,(R Z6808 u98 98),Z3327,Z3327⟩⟩,⟨⟨Z505,(R Z5129 u27 27),Z505,Z505⟩,⟨Z1733,(R (R Z5509 u26 26) u27 27),Z1733,Z1733⟩,⟨(R u49 Z2578 49),Z6120,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3689,(R (R Z7015 u64 64) u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5227 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1950,(R (R Z5607 u26 26) u32 32),Z1950,Z1950⟩,⟨(R Z2834 u103 103),Z6392,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨(R Z4142 u27 27),(R (R Z7286 u64 64) u118 118),(R Z4142 u27 27),(R Z4142 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4448 u26 26),(R (R Z7652 u88 88) u104 104),(R u1 Z44 1)⟩,⟨Z1155,(R (R Z5347 u20 20) u26 26),Z1155,Z1155⟩,⟨Z2269,(R (R (R Z5731 u32 32) u39 39) u103 103),Z2269,Z2269⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6644,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z5065 u39 39) u103 103),(R (R Z7802 u64 64) u104 104),(R u72 Z286 72)⟩,⟨(R u93 Z1493 93),(R Z5438 u26 26),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5984 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3390,(R (R Z6847 u64 64) u98 98),Z3390,Z3390⟩⟩,⟨⟨Z556,(R (R Z5157 u39 39) u103 103),Z556,Z556⟩,⟨(R Z1817 u103 103),(R Z5526 u27 27),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2616 113),(R Z6188 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3760,(R (R Z7110 u88 88) u104 104),Z3760,Z3760⟩⟩,⟨⟨Z924,(R Z5246 u26 26),Z924,Z924⟩,⟨(R u45 Z2084 45),(R (R (R Z5630 u26 26) u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2859,Z6440,Z2859,Z2859⟩,⟨Z4220,(R (R Z7361 u64 64) u98 98),Z4220,Z4220⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4522 u32 32) u39 39) u103 103),(R Z7674 u88 88),(R u1 Z101 1)⟩,⟨(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R Z5369 u20 20) u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32)⟩,⟨(R u109 Z2316 109),(R (R Z5761 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,(R (R Z6688 u64 64) u118 118),Z3211,Z3211⟩⟩,⟨⟨(R u72 Z328 72),(R Z5087 u20 20),(R Z7829 u64 64),(R u72 Z328 72)⟩,⟨(R u93 Z1532 93),(R Z5458 u32 32),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),Z6030,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3496,(R Z6864 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5182,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1833,Z5553,Z1833,Z1833⟩,⟨(R Z2679 u124 124),Z6238,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3813,Z7152,Z3813,Z3813⟩⟩,⟨⟨Z967,(R Z5267 u32 32),Z967,Z967⟩,⟨Z2165,(R (R Z5653 u27 27) u32 32),Z2165,Z2165⟩,⟨(R u113 Z2934 113),(R Z6488 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨(R (R (R Z4284 u20 20) u39 39) u103 103),(R Z7493 u104 104),(R (R (R Z4284 u20 20) u39 39) u103 103),(R (R (R Z4284 u20 20) u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4596,(R (R Z7744 u98 98) u104 104),(R u12 Z150 12)⟩,⟨Z1353,(R Z5389 u20 20),Z1353,Z1353⟩,⟨(R u45 Z2333 45),Z5807,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3299,(R Z6754 u98 98),Z3299,Z3299⟩⟩,⟨⟨(R u1 Z420 1),Z5108,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1594 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),(R Z6072 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3595,(R Z6958 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R Z746 u16 16),(R Z5209 u26 26),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u45 Z1879 45),Z5583,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2754,Z6352,Z2754,Z2754⟩,⟨Z3875,(R (R Z7237 u64 64) u88 88),Z3875,Z3875⟩⟩,⟨⟨Z1025,Z5296,Z1025,Z1025⟩,⟨Z2205,(R Z5676 u27 27),Z2205,Z2205⟩,⟨(R Z2994 u124 124),(R (R Z6566 u64 64) u98 98),(R Z2994 u124 124),(R Z2994 u124 124)⟩,⟨Z4334,(R (R Z7541 u104 104) u118 118),Z4334,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4408,(R Z7608 u104 104),(R u65 Z30 65)⟩,⟨Z1111,(R (R Z5328 u20 20) u27 27),Z1111,Z1111⟩,⟨(R u60 Z2245 60),(R (R (R Z5709 u32 32) u39 39) u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3049 u124 124),(R Z6608 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z264,Z4696,(R Z7777 u118 118),Z264⟩,⟨(R u29 Z1472 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2386 45),Z5852,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3335,(R Z6817 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R Z509 u76 76),(R Z5134 u27 27),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1737,(R (R (R Z5513 u26 26) u39 39) u103 103),Z1737,Z1737⟩,⟨(R u49 Z2588 49),(R Z6140 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3697,(R Z7026 u64 64),Z3697,Z3697⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5231,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5616 u26 26),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z2838 u103 103),(R Z6404 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨(R (R Z4159 u39 39) u103 103),(R Z7322 u98 98),(R (R Z4159 u39 39) u103 103),(R (R Z4159 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4462 u26 26),(R (R Z7659 u64 64) u88 88),(R u65 Z64 65)⟩,⟨Z1170,(R (R Z5354 u20 20) u27 27),Z1170,Z1170⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5736 u32 32),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6654 u118 118),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z290,Z5069,(R (R Z7807 u64 64) u104 104),Z290⟩,⟨(R u93 Z1497 93),(R (R Z5443 u27 27) u32 32),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2468 80),Z5996,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3454,(R Z6851 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R Z560 u76 76),Z5163,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1821,(R Z5531 u27 27),Z1821,Z1821⟩,⟨(R Z2651 u20 20),Z6200,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3765,(R (R Z7129 u98 98) u104 104),Z3765,Z3765⟩⟩,⟨⟨Z929,(R Z5251 u27 27),Z929,Z929⟩,⟨(R u109 Z2116 109),(R Z5634 u26 26),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2871,(R (R Z6456 u88 88) u98 98),Z2871,Z2871⟩,⟨Z4240,(R Z7369 u64 64),Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4529 u32 32),(R (R (R Z7681 u64 64) u88 88) u118 118),(R u65 Z115 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z5374 u20 20) u39 39) u103 103),(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨(R u109 Z2320 109),Z5769,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3242,Z6704,Z3242,Z3242⟩⟩,⟨⟨(R u72 Z334 72),(R Z5091 u32 32),(R (R Z7836 u64 64) u118 118),(R u72 Z334 72)⟩,⟨(R u93 Z1536 93),Z5464,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2510 113),Z6038,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3505,(R Z6873 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5193 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1837,(R (R Z5559 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u113 Z2719 113),(R Z6256 u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3823,(R Z7165 u118 118),Z3823,Z3823⟩⟩,⟨⟨Z971,Z5279,Z971,Z971⟩,⟨Z2175,(R (R Z5657 u27 27) u32 32),Z2175,Z2175⟩,⟨(R u60 Z2947 60),(R (R Z6538 u98 98) u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩,⟨(R Z4300 u20 20),(R Z7505 u88 88),(R Z4300 u20 20),(R Z4300 u20 20)⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4616,(R Z7748 u98 98),(R u72 Z174 72)⟩,⟨(R Z1357 u92 92),(R (R (R Z5395 u20 20) u39 39) u103 103),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2338 45),Z5816,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3306,(R Z6759 u118 118),Z3306,Z3306⟩⟩,⟨⟨(R u65 Z447 65),Z5114,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u80 Z1648 80),(R (R Z5487 u39 39) u103 103),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2528 49),Z6080,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3633,(R (R Z6981 u64 64) u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u80 Z757 80),Z5213,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u109 Z1906 109),(R (R (R (R Z5590 u26 26) u27 27) u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2796,(R Z6364 u98 98),Z2796,Z2796⟩,⟨Z3879,(R Z7251 u98 98),Z3879,Z3879⟩⟩,⟨⟨(R Z1039 u92 92),Z5302,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2219,(R (R (R Z5681 u27 27) u39 39) u103 103),Z2219,Z2219⟩,⟨Z2999,Z6574,Z2999,Z2999⟩,⟨Z4345,(R (R Z7545 u64 64) u104 104),Z4345,Z4345⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32900 ok32900)
