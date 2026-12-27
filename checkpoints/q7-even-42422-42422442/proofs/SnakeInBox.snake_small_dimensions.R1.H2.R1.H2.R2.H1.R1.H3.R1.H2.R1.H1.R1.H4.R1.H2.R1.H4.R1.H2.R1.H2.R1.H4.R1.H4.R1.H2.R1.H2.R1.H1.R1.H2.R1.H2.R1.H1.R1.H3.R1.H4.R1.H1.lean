import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s39581 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 1098959680724140052) (lf 57349)) (node (lf 4093878285) (lf 900815593925050414) (lf 9076897092324469669996) (lf 4093878285)) (node (lf 7010591510958326464662) (lf 13690830888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248672278) (lf 1099008061853302892) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 13356032135) (lf 3359035) (lf 1153056754604359702) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 7084252365015470014480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12684992669) (lf 112162266251316) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 9076590792574226530312) (lf 6376054815) (lf 6376054815))) (node (node (lf 43433863553039) (lf 3309933) (lf 8707655927592038826022) (lf 43433863553039)) (node (lf 130303739076749) (lf 138548129792016) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217821735768226848834) (lf 792718755695558664) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040927463) (lf 6789194529629104635916) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013723795) (lf 89620667285532) (lf 891813886658396216) (lf 12013723795)) (node (lf 864788446912544912) (lf 7527046288075924013086) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854107422429315212) (lf 882795697320525860) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566517) (lf 8781442890692871716878) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1204363) (lf 3178765) (lf 7305649325995941199894) (lf 1204363)) (node (lf 855771350710796430) (lf 954868679756505152) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362543157) (lf 864785691690139692) (lf 4362543157) (lf 4362543157)) (node (lf 15101255881) (lf 8559928836122088685576) (lf 15101255881) (lf 15101255881))) (node (node (lf 109960827576454) (lf 3211591) (lf 8781442902787499622436) (lf 109960827576454)) (node (lf 31338833174537) (lf 774698303698042896) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819226783) (lf 123157516910646) (lf 12819226783) (lf 12819226783)) (node (lf 876647) (lf 1153029265873731592) (lf 876647) (lf 876647))) (node (node (lf 96217938911371) (lf 3219847) (lf 8560181054193896308774) (lf 96217938911371)) (node (lf 91276186993368266130636814) (lf 918820090991149084) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729796874311) (lf 828747552983023628) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108541542600) (lf 8560172032700990390284) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117110136283269) (lf 774708756708950046) (lf 9003083065844430651448) (lf 117110136283269)) (node (lf 93091568025198314593337380) (lf 7527136360068471586846) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412365) (lf 91269867634726) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986667575) (lf 6051207677487115059220) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 7231952421693516349462) (lf 4630814725)) (node (lf 532509) (lf 963882476215304259) (lf 532509) (lf 532509)) (node (lf 516147) (lf 7379508373079091216430) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 675614716265152520) (lf 1826971) (lf 1826971))) (node (node (lf 42333143965709) (lf 3391829) (lf 8707745998485074772004) (lf 42333143965709)) (node (lf 11745468587) (lf 94567664025616) (lf 11745468587) (lf 11745468587)) (node (lf 1153027620231119024) (lf 138551351017536) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8929278100447367282850) (lf 1153049057083326472) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3288473615) (lf 774698305241579536) (lf 8707691961886615994416) (lf 3288473615)) (node (lf 105015105872015) (lf 7084369465202851627036) (lf 105015105872015) (lf 105015105872015)) (node (lf 15638012041) (lf 891797947900542990) (lf 15638012041) (lf 15638012041)) (node (lf 13429720636300764741676) (lf 9076861010750892507148) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118209782145171) (lf 10603749406) (lf 9003074065242245660740) (lf 118209782145171)) (node (lf 134702322458773) (lf 123155906297886) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309199059) (lf 1107982275759226928) (lf 16309199059) (lf 16309199059)) (node (lf 1007723) (lf 747678907372978196) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4764803079) (lf 3440943) (lf 8560181045397803286550) (lf 4764803079)) (node (lf 29140078370853) (lf 14362001475) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575925) (lf 11677581358) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 6494001586253917896712) (lf 15101305045) (lf 15101305045))) (node (node (lf 95118293082253) (lf 3408225) (lf 140748494864420) (lf 95118293082253)) (node (lf 90673421238059478307651596) (lf 864770298527350800) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 97926681079912863791333380) (lf 16912449614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 6125057699778824273932) (lf 15906676933) (lf 15906676933))) (node (node (lf 97316510998665) (lf 13087408144) (lf 1107982273275887664) (lf 97316510998665)) (node (lf 35737416605737) (lf 963856087936253980) (lf 35737416605737) (lf 35737416605737)) (node (lf 59928551661581) (lf 1071941933398343700) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648378493627121710) (lf 8707601871202370748430) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 3825393673) (lf 138549404860456) (lf 140753058463824) (lf 3825393673)) (node (lf 93696104730989123407757334) (lf 918833285130780712) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443416787) (lf 1071965573368102982) (lf 16443416787) (lf 16443416787)) (node (lf 17248936159) (lf 1153022669609173012) (lf 17248936159) (lf 17248936159))))) (node (node (node (node (lf 548871) (lf 3416479) (lf 8781695095570539806740) (lf 548871)) (node (lf 85837127663780156267462668) (lf 11678277678) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9076653869361651826838) (lf 15033172008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577650899) (lf 140753327317100) (lf 16577650899) (lf 16577650899))) (node (node (lf 2751537157) (lf 3522875) (lf 7305658340891777351716) (lf 2751537157)) (node (lf 819750800901554310) (lf 8264843985735028801552) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4362592311) (lf 117659824472116) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 828737103596027912) (lf 15101321375) (lf 15101321375))) (node (node (lf 43432789794823) (lf 3285391) (lf 1153018272770555942) (lf 43432789794823)) (node (lf 8707655931444491223180) (lf 7526983236581629083676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 98531217821735768159698950) (lf 85221278613512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577847527) (lf 8560081960708442816524) (lf 16577847527) (lf 16577847527))) (node (node (lf 1946329107) (lf 954870333855924252) (lf 1153030368606601272) (lf 1946329107)) (node (lf 3691421747) (lf 783713201815928862) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806791) (lf 90165322481691) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104664461493) (lf 9002839848374808018958) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1597587) (lf 3162383) (lf 8781388851895389683734) (lf 1597587)) (node (lf 8191210140077751713934) (lf 12886237248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362543145) (lf 109962706092076) (lf 4362543145) (lf 4362543145)) (node (lf 15034138824) (lf 7231790284410349322248) (lf 15034138824) (lf 15034138824))) (node (node (lf 80396297311661228071944203) (lf 3342663) (lf 7231952429390097743908) (lf 80396297311661228071944203)) (node (lf 26940786647049) (lf 864770297587630096) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362543153) (lf 7822338327135587500096) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 8781541966586139164680) (lf 1990885) (lf 1990885))) (node (node (lf 783705509597364358) (lf 3441021) (lf 1071947978161913894) (lf 783705509597364358)) (node (lf 91277957943850287122137102) (lf 1008892084880736284) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535120437257) (lf 1044920335097200652) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 8560181039900245147660) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087049461892) (lf 864780749256523806) (lf 8560181070686570725444) (lf 954862087049461892)) (node (lf 101716973740181) (lf 105563719991326) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395977) (lf 1107976778201088038) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 8707538824106122330132) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 8707691947592964833302) (lf 13221568645)) (node (lf 6510092317) (lf 13690830915) (lf 6510092317) (lf 6510092317)) (node (lf 1564861) (lf 100067235512366) (lf 1564861) (lf 1564861)) (node (lf 999920077649821850) (lf 9002686722688942260232) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 81000833945388945089052676) (lf 3408215) (lf 891802891542118436) (lf 81000833945388945089052676)) (node (lf 15772016811) (lf 7822203192758487072784) (lf 15772016811) (lf 15772016811)) (node (lf 614467) (lf 9298113886230101524552) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1153051256106614792) (lf 7047258181) (lf 7047258181))) (node (node (lf 26939175837705) (lf 864770297789153296) (lf 7305793455477668479024) (lf 26939175837705)) (node (lf 8781505959783715651750) (lf 7527136358968959959068) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5302214667) (lf 1071941932995690510) (lf 5302214667) (lf 5302214667)) (node (lf 130307497500845) (lf 9002677718788222386190) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782145159) (lf 107213926793256) (lf 1062958370958999622) (lf 118209782145159)) (node (lf 9002839869819446395028) (lf 900814488306286632) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309182611) (lf 101165472284728) (lf 16309182611) (lf 16309182611)) (node (lf 14020088513050675216444) (lf 7231916391796985692180) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2617434119) (lf 3211569) (lf 1044917583902015510) (lf 2617434119)) (node (lf 88255274414894044026257412) (lf 15033172035) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074909) (lf 9298167915131978907694) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 8707610875103090622472) (lf 14832804045) (lf 14832804045))) (node (node (lf 112710479093893) (lf 3162467) (lf 9076843009546522525732) (lf 112710479093893)) (node (lf 130304007577771) (lf 9298023783451228373008) (lf 130304007577771) (lf 130304007577771)) (node (lf 125907840344261) (lf 138552693194836) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 7305649320498383061004) (lf 15369543845) (lf 15369543845))) (node (node (lf 96766755192972) (lf 878288799225069596) (lf 1153049059767681072) (lf 96766755192972)) (node (lf 91880723694654925561987088) (lf 9298122869240100470812) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 100344827939107644646129676) (lf 828747553654112278) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407344877742) (lf 1153011674090078222) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 466953) (lf 864785690951942188) (lf 140753326932048) (lf 466953)) (node (lf 105015777091751) (lf 1135006070465789992) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443482325) (lf 130852286480464) (lf 16443482325) (lf 16443482325)) (node (lf 140753999085758) (lf 8781532965983954173972) (lf 140753999085758) (lf 140753999085758))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 9003074038853966594068) (lf 1138821)) (node (lf 990895282651873428) (lf 1008905283517022260) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 3825655861) (lf 783720898397323308) (lf 3825655861) (lf 3825655861)) (node (lf 16577650887) (lf 6493884492663606050824) (lf 16577650887) (lf 16577650887))) (node (node (lf 4899282953) (lf 3522881) (lf 9002758795676143108132) (lf 4899282953)) (node (lf 8486322024707295297670) (lf 6346391609265000529936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228243487) (lf 7527136373262611120182) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 9002839845076273135624) (lf 1843297) (lf 1843297))) (node (node (lf 81605370723237347941498886) (lf 3252619) (lf 8560118003799113007142) (lf 81605370723237347941498886)) (node (lf 1433647) (lf 86871887822876) (lf 1433647) (lf 1433647)) (node (lf 963880284776317062) (lf 1107970729612066824) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781927) (lf 8560117989505461846028) (lf 16577781927) (lf 16577781927))) (node (node (lf 5704491029) (lf 10940022812) (lf 1098979471933440056) (lf 5704491029)) (node (lf 16308936883) (lf 810734799580200990) (lf 16308936883) (lf 16308936883)) (node (lf 61028197556295) (lf 1062939682415673380) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135041812513849524) (lf 1044913185855504398) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1409359877) (lf 3162391) (lf 747680006884605974) (lf 1409359877)) (node (lf 6509813789) (lf 918844280247222307) (lf 6509813789) (lf 6509813789)) (node (lf 105565532897460) (lf 112161729380396) (lf 105565532897460) (lf 105565532897460)) (node (lf 761883) (lf 8707529810309797806088) (lf 761883) (lf 761883))) (node (node (lf 11476787339) (lf 3359055) (lf 8707691955289546227748) (lf 11476787339)) (node (lf 57727112224777) (lf 9664004112) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197744817) (lf 963875879145553984) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990887) (lf 1062924286098538504) (lf 1990887) (lf 1990887))) (node (node (lf 1187857) (lf 3383707) (lf 1153049059096592422) (lf 1187857)) (node (lf 131403519221931) (lf 7527046286976412385308) (lf 131403519221931) (lf 131403519221931)) (node (lf 128106595147973) (lf 1107970729880502284) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 1044912086343876620) (lf 15906726059) (lf 15906726059))) (node (node (lf 3691241495) (lf 918841536971112478) (lf 1153030369411907652) (lf 3691241495)) (node (lf 103916265447589) (lf 7822338308443889827870) (lf 103916265447589) (lf 103916265447589)) (node (lf 101553310987325458780586000) (lf 828759096714264624) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986913385) (lf 6789140490831622602772) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 1153022669743390742) (lf 11074183301)) (node (lf 6510092305) (lf 117653516173347) (lf 6510092305) (lf 6510092305)) (node (lf 1564851) (lf 7822320302841473335342) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 6789140484234552836104) (lf 8389402717) (lf 8389402717))) (node (node (lf 95117487743115) (lf 3539287) (lf 9002902910864219226148) (lf 95117487743115)) (node (lf 59926403964965) (lf 7822230214356251344912) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663171) (lf 13690847308) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 6493893502061884063756) (lf 7852564549) (lf 7852564549))) (node (node (lf 44533509398541) (lf 79170072240144) (lf 1153029268558086192) (lf 44533509398541)) (node (lf 8781505959233624260750) (lf 8265006121918684200988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679437) (lf 747682760227078164) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 1153003977508569102) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 963870385950048390) (lf 112161125400616) (lf 8707908146763358076998) (lf 963870385950048390)) (node (lf 31339772698647) (lf 11543085096) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 891820488761327684) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304224719069) (lf 9002803822876323872788) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 8707908120375079010326) (lf 10134560903)) (node (lf 1026919682631049378) (lf 16912769148) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8389107741) (lf 7822284277342989189172) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 6789194527430081380360) (lf 14832738461) (lf 14832738461))) (node (node (lf 7526974222789667537028) (lf 3211625) (lf 9076870031144286797860) (lf 7526974222789667537028)) (node (lf 103915728511141) (lf 7822338300747308433424) (lf 103915728511141) (lf 103915728511141)) (node (lf 125907840311429) (lf 96767426125872) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274567) (lf 8781388846397831544844) (lf 7047274567) (lf 7047274567))) (node (node (lf 1543675923) (lf 774704902311346204) (lf 1153055656837546032) (lf 1543675923)) (node (lf 11215908654132547092496) (lf 783713199668396062) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 130306960629957) (lf 1044920335768289302) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443662547) (lf 8560036925811680657422) (lf 16443662547) (lf 16443662547))) (node (node (lf 253979) (lf 94568939372588) (lf 8781713156148537688168) (lf 253979)) (node (lf 135802102669479) (lf 963875879145439272) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443416725) (lf 17181139024) (lf 16443416725) (lf 16443416725)) (node (lf 17249050849) (lf 8560181044298291658772) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 6125057705276382412822) (lf 1138823)) (node (lf 2080563215) (lf 12215148598) (lf 2080563215) (lf 2080563215)) (node (lf 3825655849) (lf 7822230229749414133804) (lf 3825655849) (lf 3825655849)) (node (lf 135804116066455) (lf 8781280757807751200776) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 79174032212100) (lf 3227973) (lf 7305703376888051138596) (lf 79174032212100)) (node (lf 57727112241189) (lf 7526983229984559317008) (lf 57727112241189) (lf 57727112241189)) (node (lf 1581247) (lf 112162400469046) (lf 1581247) (lf 1581247)) (node (lf 140752589668572) (lf 8560172030501967134728) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 96216999387275) (lf 3449251) (lf 8560172046994641551398) (lf 96216999387275)) (node (lf 25841409253391) (lf 810733698323644444) (lf 25841409253391) (lf 25841409253391)) (node (lf 1646665) (lf 698140415009931276) (lf 1646665) (lf 1646665)) (node (lf 7047028777) (lf 9076626823570268815372) (lf 7047028777) (lf 7047028777))) (node (node (lf 117108525670547) (lf 1134992876326379548) (lf 9003056044246666379320) (lf 117108525670547)) (node (lf 64324987412517) (lf 9297969747952281223198) (lf 64324987412517) (lf 64324987412517)) (node (lf 100948774286038799349235726) (lf 792724804284579878) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2023543) (lf 1153049057485979662) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483134469) (lf 3490073) (lf 792716003158392854) (lf 2483134469)) (node (lf 4362330129) (lf 112155421147171) (lf 4362330129) (lf 4362330129)) (node (lf 12886417590) (lf 116559775957036) (lf 12886417590) (lf 12886417590)) (node (lf 1810643) (lf 6493929528659879837704) (lf 1810643) (lf 1810643))) (node (node (lf 1155085) (lf 3178833) (lf 1153022670682914852) (lf 1155085)) (node (lf 57728185999369) (lf 7084324422609508073488) (lf 57728185999369) (lf 57728185999369)) (node (lf 141300197695665) (lf 9298113881832055013440) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925315) (lf 140746615816200) (lf 1925315) (lf 1925315))) (node (node (lf 44531361898509) (lf 734173610343907344) (lf 7231952435987167510576) (lf 44531361898509)) (node (lf 131403519221903) (lf 783712102304301084) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147913) (lf 747682759824424974) (lf 128106595147913) (lf 128106595147913)) (node (lf 1071986469458493610) (lf 140746884251660) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 47832447049751) (lf 963857187447791646) (lf 140750642348100) (lf 47832447049751)) (node (lf 134702591025317) (lf 10603839518) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 1044931880975925296) (lf 1728595) (lf 1728595)) (node (lf 206716105818168) (lf 8560027921910960783380) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 1105927) (lf 3375405) (lf 8707745990788493377558) (lf 1105927)) (node (lf 1368227) (lf 1597518) (lf 1368227) (lf 1368227)) (node (lf 1466523) (lf 8265060175009817395246) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 8707601867903835865096) (lf 6241820701) (lf 6241820701))) (node (node (lf 112711552835723) (lf 3473755) (lf 1062939679261327396) (lf 112711552835723)) (node (lf 33538124849165) (lf 7527091316375616405520) (lf 33538124849165) (lf 33538124849165)) (node (lf 55531042086981) (lf 138552156323916) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443580645) (lf 1153002877862707212) (lf 16443580645) (lf 16443580645))) (node (node (lf 5436219409) (lf 1008895936393117712) (lf 1153030368069730352) (lf 5436219409)) (node (lf 26941189365777) (lf 109961632350236) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928820162629) (lf 891797948303196180) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 7231862345302922264590) (lf 1957999) (lf 1957999))) (node (node (lf 1543675913) (lf 116561319460904) (lf 9076861042636729712710) (lf 1543675913)) (node (lf 93694038668630720082395158) (lf 95662746484776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544200348022960848916) (lf 1071964473856475204) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1153060608667254972) (lf 8707691946493453205524) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 9076861016248450646038) (lf 11208351879)) (node (lf 1368103) (lf 702640709391581200) (lf 1368103) (lf 1368103)) (node (lf 16980123837) (lf 7527172400960118521908) (lf 16980123837) (lf 16980123837)) (node (lf 6510338135) (lf 8560081958509419560968) (lf 6510338135) (lf 6510338135))) (node (node (lf 7527046286980976582788) (lf 3457387) (lf 7231916401692590342182) (lf 7527046286980976582788)) (node (lf 130304812916909) (lf 116557896908816) (lf 130304812916909) (lf 130304812916909)) (node (lf 8412670170696942895236) (lf 698139315229851656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 6789149493632830849036) (lf 7449927719) (lf 7449927719))) (node (node (lf 5570224147) (lf 864780749122306076) (lf 8707746009480191049784) (lf 5570224147)) (node (lf 106114751766673) (lf 86866653413406) (lf 106114751766673) (lf 106114751766673)) (node (lf 1062970472097464516) (lf 1107970730551590934) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1108019665060905138) (lf 7231916388498450808846) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1269907) (lf 11544059948) (lf 1153055660595642472) (lf 1269907)) (node (lf 135801968418967) (lf 109956397858856) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002017000365523092) (lf 1099005862830047336) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304157438144) (lf 9076689878363098628116) (lf 141304157438144) (lf 141304157438144)))))) (node (node (node (node (node (lf 90117) (lf 3293443) (lf 1107966880113098772) (lf 90117)) (node (lf 6241361933) (lf 918829992434565166) (lf 1153056760375722092) (lf 6241361933)) (node (lf 9076653869361651925158) (lf 14227767336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419007622332438) (lf 1108015258624950299) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 7305658333200028598407) (lf 3391803) (lf 6494001601647080685604) (lf 7305658333200028598407)) (node (lf 88859811120685952352403462) (lf 7379400270195359711248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16980091053) (lf 12080234548) (lf 16980091053) (lf 16980091053)) (node (lf 6375989279) (lf 1153018270757289992) (lf 6375989279) (lf 6375989279))) (node (node (lf 25840603750411) (lf 3342701) (lf 8781442903887011250214) (lf 25840603750411)) (node (lf 130304812884109) (lf 711654505716105244) (lf 130304812884109) (lf 130304812884109)) (node (lf 98530627489893313900199942) (lf 828747552714588168) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577798375) (lf 7231916387398939181068) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161207443) (lf 107212853329948) (lf 8560181064089500958776) (lf 14161207443)) (node (lf 105564995960976) (lf 8264916051025648255006) (lf 105564995960976) (lf 105564995960976)) (node (lf 1062970472097415308) (lf 891802890870751259) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7852433461) (lf 1153018271159943182) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1335435) (lf 3195149) (lf 738672807629848598) (lf 1335435)) (node (lf 999886538786652302) (lf 963875879145463872) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 3825639465) (lf 7896071249239915102252) (lf 3825639465) (lf 3825639465)) (node (lf 15101239497) (lf 6124985639985762959368) (lf 15101239497) (lf 15101239497))) (node (node (lf 109960827576452) (lf 3227975) (lf 9002803831672416895012) (lf 109960827576452)) (node (lf 57728185999399) (lf 783705503087001616) (lf 57728185999399) (lf 57728185999399)) (node (lf 1564847) (lf 138550679928886) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 891787498379329544) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96217938911367) (lf 3375485) (lf 1153030367398641702) (lf 96217938911367)) (node (lf 91277957943850287122169894) (lf 85767141785628) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535120453641) (lf 882790748511567884) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638249672) (lf 8707745985290935238668) (lf 15638249672) (lf 15638249672))) (node (node (lf 810733704834072708) (lf 774706001822973982) (lf 1153055657374416952) (lf 810733704834072708)) (node (lf 93091568025198314593337364) (lf 864777995108745246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535523155985) (lf 1044926383417786406) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880279) (lf 6493929535256949604372) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 9463472261) (lf 3359007) (lf 7305739397988488773654) (lf 9463472261)) (node (lf 794653) (lf 1008918479804039244) (lf 794653) (lf 794653)) (node (lf 516139) (lf 98967723868206) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 8559964864919107715080) (lf 1728715) (lf 1728715))) (node (node (lf 42334217707533) (lf 3424597) (lf 8781532974780047196196) (lf 42334217707533)) (node (lf 11611234443) (lf 9297933711458680799248) (lf 11611234443) (lf 11611234443)) (node (lf 1153027620096901296) (lf 918844280381472840) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876069) (lf 8781713103371979554824) (lf 1876069) (lf 1876069))) (node (node (lf 5435957263) (lf 783715955024183312) (lf 8781478938181588418608) (lf 5435957263)) (node (lf 131404458746023) (lf 8264961085922410414108) (lf 131404458746023) (lf 131404458746023)) (node (lf 1044945627757707400) (lf 85221681266702) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639757) (lf 1153051256375050252) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100615985488007) (lf 13087522846) (lf 9076861041537218084932) (lf 100615985488007)) (node (lf 6936804533563976614036) (lf 138549069316126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 140749300785200) (lf 14295916691) (lf 14295916691)) (node (lf 2072701) (lf 8560036929110215540756) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1543626759) (lf 3457327) (lf 8781541974282720559126) (lf 1543626759)) (node (lf 88253503491431971867082756) (lf 1135024762163740739) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575917) (lf 116559910174766) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 6789149491433807593480) (lf 15101305037) (lf 15101305037))) (node (node (lf 112710479126669) (lf 3440993) (lf 8707908128071660404772) (lf 112710479126669)) (node (lf 90673421238057828838834188) (lf 7822284257551779889168) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 97926681115941660810297348) (lf 117661971955796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 6493992581253686394892) (lf 15906676901) (lf 15906676901))) (node (node (lf 792713258540826760) (lf 1134986279256612880) (lf 140749300170800) (lf 792713258540826760)) (node (lf 26941055115281) (lf 10469621788) (lf 26941055115281) (lf 26941055115281)) (node (lf 100344827939109294114947140) (lf 738675561106538518) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1648378493358686254) (lf 8781388847497343172622) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 172041) (lf 138551552344104) (lf 1071986461069115472) (lf 172041)) (node (lf 101717107957927) (lf 954862082686615592) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916693) (lf 1098987171132375110) (lf 14295916693) (lf 14295916693)) (node (lf 17248936127) (lf 7305793440084505690132) (lf 17248936127) (lf 17248936127))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 9003056024455457079316) (lf 155659)) (node (lf 103914386137229) (lf 864790088998453300) (lf 103914386137229) (lf 103914386137229)) (node (lf 9076653868811560468630) (lf 16912449576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134423) (lf 1099009161364930670) (lf 14430134423) (lf 14430134423))) (node (node (lf 40134925950981) (lf 3350935) (lf 747687703466000420) (lf 40134925950981)) (node (lf 1035927981531652258) (lf 85771570872336) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4362592303) (lf 123157382692916) (lf 4362592303) (lf 4362592303)) (node (lf 1827031) (lf 8560117987306438590472) (lf 1827031) (lf 1827031))) (node (node (lf 43433863667727) (lf 3309935) (lf 7231952430489609371686) (lf 43433863667727)) (node (lf 8707709976289488486540) (lf 711654508266242076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 127008023060679) (lf 1044920334828765192) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 1153018271025725452) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190509587) (lf 963856087936163868) (lf 1044936275599687736) (lf 46731190509587)) (node (lf 7717969971) (lf 95668115193886) (lf 7717969971) (lf 7717969971)) (node (lf 44535523106831) (lf 90170356006948) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104664330421) (lf 1153022669206519822) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 7158066364012550996100) (lf 3211535) (lf 9002749780780306956310) (lf 7158066364012550996100)) (node (lf 253981) (lf 12885450816) (lf 253981) (lf 253981)) (node (lf 532537) (lf 918828887218683948) (lf 532537) (lf 532537)) (node (lf 15034122440) (lf 7305577260705321746440) (lf 15034122440) (lf 15034122440))) (node (node (lf 9597722763) (lf 3391821) (lf 7305739405685070168100) (lf 9597722763)) (node (lf 57727649128485) (lf 900799095143464976) (lf 57727649128485) (lf 57727649128485)) (node (lf 11806208975238779568176) (lf 7896125303430559924288) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 9002902895471056437256) (lf 1876163) (lf 1876163))) (node (node (lf 783713206245908618) (lf 3473789) (lf 140748629082150) (lf 783713206245908618)) (node (lf 91277957943849737030778894) (lf 10469310492) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 57729259970569) (lf 1062934733606715404) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176133265261412394) (lf 8707754992490189996044) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 954862087519248516) (lf 864777994370547742) (lf 8707755023276515573828) (lf 954862087519248516)) (node (lf 134702591025331) (lf 9298023791147809767454) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535388905489) (lf 140748629696550) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577650871) (lf 1153003977911222292) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 8781478923887937257494) (lf 10000375941)) (node (lf 532497) (lf 13691805772) (lf 532497) (lf 532497)) (node (lf 1548467) (lf 7527136368864564609070) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 1153003977105915912) (lf 1810525) (lf 1810525))) (node (node (lf 81000834017446539126980612) (lf 3424599) (lf 8560181053094384680996) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 95667175669776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 680003) (lf 117661166649416) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 1153055654153191432) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361882121) (lf 878307490117713936) (lf 882802289357127728) (lf 44531361882121)) (node (lf 8781442908838841073806) (lf 864776895597117468) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15772262603) (lf 1107970730014720014) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 1153002877996924942) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 819742003734659206) (lf 95668450738216) (lf 1098987168514834502) (lf 819742003734659206)) (node (lf 9002857884217955877012) (lf 918828887084204072) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8929188018558074372242) (lf 1044936279022436408) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 14020088513050138345532) (lf 7305703368091958116372) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4764917767) (lf 3244337) (lf 1062931982679932950) (lf 4764917767)) (node (lf 99517413499013) (lf 15033983072) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107765) (lf 138550143057966) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 8781397851398063046664) (lf 16980353237) (lf 16980353237))) (node (node (lf 112711552835717) (lf 3195235) (lf 1153049058962374692) (lf 112711552835717)) (node (lf 95119232770189) (lf 7527172381168909221904) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713432342661) (lf 123159664394326) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 738667310071709708) (lf 1892455) (lf 1892455))) (node (node (lf 96766755192968) (lf 89620666974236) (lf 9003074054247129382960) (lf 96766755192968)) (node (lf 11215841098488869093392) (lf 123155772080156) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 130305886871749) (lf 882790749182656534) (lf 130305886871749) (lf 130305886871749)) (node (lf 1990771) (lf 6494001589552452780046) (lf 1990771) (lf 1990771))) (node (node (lf 1261038683465875464) (lf 918828887084204067) (lf 140753461166160) (lf 1261038683465875464)) (node (lf 105015777091735) (lf 900819985864507432) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803989) (lf 134150821412944) (lf 14832803989) (lf 14832803989)) (node (lf 140753998954686) (lf 9002893894868871446548) (lf 140753998954686) (lf 140753998954686))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 9076861015148939018260) (lf 1204357)) (node (lf 990895282651873420) (lf 12080930868) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 3825655861) (lf 8264925065921484406828) (lf 3825655861) (lf 3825655861)) (node (lf 14430036119) (lf 6789032397843495747592) (lf 14430036119) (lf 14430036119))) (node (node (lf 79791760605864921497911300) (lf 3547567) (lf 1153012775078117412) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 6420178585559972954128) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575607) (lf 105565330604086) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348688) (lf 1153022668803866632) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 81605370723245044590043146) (lf 3375481) (lf 8707691956389057855526) (lf 81605370723245044590043146)) (node (lf 26941189316623) (lf 9297870667660967264284) (lf 26941189316623) (lf 26941189316623)) (node (lf 1035937878814244998) (lf 140747891343368) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 8707691942095406694412) (lf 15503777959) (lf 15503777959))) (node (node (lf 5704687637) (lf 10469531676) (lf 140749837041720) (lf 5704687637)) (node (lf 12282388627) (lf 7822230222052832739358) (lf 12282388627) (lf 12282388627)) (node (lf 61029271330887) (lf 1071946881670430756) (lf 61029271330887) (lf 61029271330887)) (node (lf 1103514964915290292) (lf 1062927584633421838) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2483101701) (lf 3277079) (lf 8707610882799672016918) (lf 2483101701)) (node (lf 253969) (lf 918844288233209928) (lf 253969) (lf 253969)) (node (lf 105565532897460) (lf 9298077842039919706156) (lf 105565532897460) (lf 105565532897460)) (node (lf 778323) (lf 8781316786604770230280) (lf 778323) (lf 778323))) (node (node (lf 13624270987) (lf 3408207) (lf 8781478931584518651940) (lf 13624270987)) (node (lf 31339370061833) (lf 6420241635954756255760) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115557171377) (lf 12885540928) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892547) (lf 1071931485487497224) (lf 1892547) (lf 1892547))) (node (node (lf 9346855575561) (lf 734172510832263184) (lf 9003074048749571244070) (lf 9346855575561)) (node (lf 105015240155303) (lf 7895981168451274506268) (lf 105015240155303) (lf 105015240155303)) (node (lf 110514274869385) (lf 698139315632504846) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 1062926485121794060) (lf 16040943819) (lf 16040943819))) (node (node (lf 5838725143) (lf 86866653634590) (lf 1044942872669454404) (lf 5838725143)) (node (lf 103916265447573) (lf 112160789856286) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396576851988690042896) (lf 882802294390292528) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986913337) (lf 7231862348601457147924) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 7305793441184017317910) (lf 13221666949)) (node (lf 303139) (lf 117653516173379) (lf 303139) (lf 303139)) (node (lf 1564843) (lf 109962840309806) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 7305649318299359805448) (lf 6510321693) (lf 6510321693))) (node (node (lf 112709673787531) (lf 3359067) (lf 9076689887159191650340) (lf 112709673787531)) (node (lf 26941055082509) (lf 98965710602256) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 116561923440716) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 639588118269378572) (lf 7852564517) (lf 7852564517))) (node (node (lf 3288473609) (lf 107212048023568) (lf 891809488611885104) (lf 3288473609)) (node (lf 1450033) (lf 105563585773596) (lf 1450033) (lf 1450033)) (node (lf 59928551710789) (lf 792718756500865044) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413930401964) (lf 6125057700878335901710) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 963870386419851398) (lf 112163272884264) (lf 8781695123058330501190) (lf 963870386419851398)) (node (lf 65424767508519) (lf 864786790262095912) (lf 65424767508519) (lf 65424767508519)) (node (lf 51132995510293) (lf 107762542051396) (lf 51132995510293) (lf 51132995510293)) (node (lf 141304224653533) (lf 7305739396888977145876) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 8781695096670051434518) (lf 11208302727)) (node (lf 1026915284114751620) (lf 16912449603) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953559221) (lf 8265006135112823734324) (lf 12953559221) (lf 12953559221)) (node (lf 16980353181) (lf 7231916385199915925512) (lf 16980353181) (lf 16980353181))) (node (node (lf 7527046280383705464964) (lf 3228009) (lf 1153052357497307172) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 112159850332176) (lf 97318390243469) (lf 97318390243469)) (node (lf 8412670172896167502018) (lf 129752774959212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 9002749775282748817420) (lf 7047274535) (lf 7047274535))) (node (node (lf 3422724115) (lf 878296495806578716) (lf 7305793459875714990136) (lf 3422724115)) (node (lf 106114751783085) (lf 864777994169024542) (lf 106114751783085) (lf 106114751783085)) (node (lf 121509793800333) (lf 1062934734277804054) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662515) (lf 8781397854696597929998) (lf 16443662515) (lf 16443662515))) (node (node (lf 221195) (lf 963877534184423468) (lf 9003074085033454960744) (lf 221195)) (node (lf 135802102669463) (lf 1008911876090232872) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705007206597) (lf 17180876880) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249050817) (lf 8707754996888236507156) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 6493992586751244533782) (lf 1204359)) (node (lf 86441664369572064459407374) (lf 918839882200670272) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 3825655849) (lf 98967589650476) (lf 3825655849) (lf 3825655849)) (node (lf 9076798001593970114710) (lf 6124958618387998687240) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 900799099506311300) (lf 3293509) (lf 792723699739787300) (lf 900799099506311300)) (node (lf 31339370061863) (lf 711647911196475408) (lf 31339370061863) (lf 31339370061863)) (node (lf 12819292335) (lf 12214452278) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 8707745983091911983112) (lf 843877) (lf 843877))) (node (node (lf 87420906365063) (lf 3506553) (lf 8707745999584586399782) (lf 87420906365063)) (node (lf 61026049810471) (lf 819740897712603164) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535120453701) (lf 738675560435449868) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282128667113555558440) (lf 1153022669072302092) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 99516339626117) (lf 1135014318951071772) (lf 1153049060304551992) (lf 99516339626117)) (node (lf 31339638464533) (lf 7084369466302363254814) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929465358) (lf 828753601303609382) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986896951) (lf 9003074035555431710734) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4630618117) (lf 3375389) (lf 8707655918795945803798) (lf 4630618117)) (node (lf 6509813777) (lf 112161125417036) (lf 6509813777) (lf 6509813777)) (node (lf 12886417588) (lf 117659287601196) (lf 12886417588) (lf 12886417588)) (node (lf 1810635) (lf 6789077433839769534472) (lf 1810635) (lf 1810635))) (node (node (lf 24740957888523) (lf 3211601) (lf 7305793448880598712356) (lf 24740957888523)) (node (lf 1400875) (lf 7527046280379342618640) (lf 1400875) (lf 1400875)) (node (lf 869299194305118384) (lf 117660629778496) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925283) (lf 8707908112678497615880) (lf 1925283) (lf 1925283))) (node (node (lf 1140973577) (lf 711647910458277904) (lf 7305739412282139934768) (lf 1140973577)) (node (lf 96218744414351) (lf 95667980976156) (lf 96218744414351) (lf 96218744414351)) (node (lf 15638012101) (lf 792718756098211854) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 8707908114877520871436) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546408279781031942) (lf 1008895937332641822) (lf 8707908145663846449220) (lf 84023517546408279781031942)) (node (lf 134702591025301) (lf 116558836432926) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 1062946279485440048) (lf 5839167571) (lf 5839167571)) (node (lf 206716105719864) (lf 9002749779680795328532) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 1006706695) (lf 3391789) (lf 8781532967083465801750) (lf 1006706695)) (node (lf 1400995) (lf 963886874261880899) (lf 1400995) (lf 1400995)) (node (lf 1400987) (lf 112161863598126) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 8781388844198808289288) (lf 8389369933) (lf 8389369933))) (node (node (lf 86321394720901) (lf 3490139) (lf 1071946878650286116) (lf 86321394720901)) (node (lf 59926403915789) (lf 100065222246416) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734412128261) (lf 14227767374) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241477) (lf 6051207673089068548108) (lf 15638241477) (lf 15638241477))) (node (node (lf 79724190736521) (lf 1008913528579162128) (lf 1044931877553176624) (lf 79724190736521)) (node (lf 35737416622121) (lf 918820091125661724) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535388872717) (lf 85222083919892) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076637231) (lf 7305649321597894688782) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 3825393685) (lf 117660831105064) (lf 1062977062656868432) (lf 3825393685)) (node (lf 93696104730989123407855654) (lf 11677319208) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509879316) (lf 108862053679174) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1139544861982818492) (lf 8781478922788425629716) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 13355835527) (lf 3473719) (lf 1153051257046138902) (lf 13355835527)) (node (lf 30239724216359) (lf 6346382602065745772560) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685058221) (lf 7822320306140008218676) (lf 12685058221) (lf 12685058221)) (node (lf 6510338127) (lf 8707655911099364409352) (lf 6510338127) (lf 6510338127))) (node (node (lf 1171471) (lf 3178861) (lf 7305703377987562766374) (lf 1171471)) (node (lf 130304007577741) (lf 9298113855443775946768) (lf 130304007577741) (lf 130304007577741)) (node (lf 8412670172895966150788) (lf 698140414741495816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798663) (lf 747674509326467084) (lf 7986798663) (lf 7986798663))) (node (node (lf 10134659219) (lf 864776894858919964) (lf 8781532985775163473976) (lf 10134659219)) (node (lf 864788446912544912) (lf 10603528222) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990904631520952460) (lf 747687708499165220) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007157) (lf 7305703364793423233038) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 11543273516) (lf 1153056760107286632) (lf 1269899)) (node (lf 105015642742935) (lf 963880277192015912) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 1108013062084804712) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 1153030366190682132) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 140747421122580) (lf 155653)) (node (lf 33537050976269) (lf 95668451000366) (lf 33537050976269) (lf 33537050976269)) (node (lf 9076653869361651925142) (lf 1135023662652096552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248573974) (lf 1108015261108060268) (lf 12618104422856248573974) (lf 12618104422856248573974))) (node (node (lf 1122313) (lf 3473723) (lf 6789149506826970382372) (lf 1122313)) (node (lf 100617059360903) (lf 7526974222785304559632) (lf 100617059360903) (lf 100617059360903)) (node (lf 16980091037) (lf 8265096207105371308084) (lf 16980091037) (lf 16980091037)) (node (lf 15101321431) (lf 7231952413996934955016) (lf 15101321431) (lf 15101321431))) (node (node (lf 43432789794827) (lf 3162479) (lf 9002803832771928522790) (lf 43432789794827)) (node (lf 6936768500368374268044) (lf 6346391615862070296604) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 98531217785703672605851654) (lf 882790748243132424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 7305703363693911605260) (lf 15638257863) (lf 15638257863))) (node (node (lf 7748434236364146507923) (lf 954852741669879836) (lf 9002902921859335503928) (lf 7748434236364146507923)) (node (lf 105564995944592) (lf 94568603549726) (lf 105564995944592) (lf 105564995944592)) (node (lf 44535523139655) (lf 891802896575283236) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727329169461) (lf 828740402130911246) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1597579) (lf 3244301) (lf 8560027923010472411158) (lf 1597579)) (node (lf 999903581552459926) (lf 1008911880586788928) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 3825639465) (lf 105564659515436) (lf 3825639465) (lf 3825639465)) (node (lf 15034138836) (lf 6493920521460625080328) (lf 15034138836) (lf 15034138836))) (node (node (lf 1138699) (lf 3260743) (lf 9076590807967389319204) (lf 1138699)) (node (lf 57727112241161) (lf 810727101253877776) (lf 57727112241161) (lf 57727112241161)) (node (lf 1564831) (lf 109964048269376) (lf 1564831) (lf 1564831)) (node (lf 1892581) (lf 8560181037701221892104) (lf 1892581) (lf 1892581))) (node (node (lf 6420178585566483398790) (lf 3391869) (lf 1044926379995037734) (lf 6420178585566483398790)) (node (lf 91277957880799342247591950) (lf 954848888546983964) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729259986953) (lf 891797947766325260) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638233288) (lf 1153029266142167052) (lf 15638233288) (lf 15638233288))) (node (node (lf 954848892909928580) (lf 878296495940796446) (lf 1153056756886061112) (lf 954848892909928580)) (node (lf 93091568025198314593222676) (lf 7896071241543333707806) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750412361) (lf 1062940781927301158) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880247) (lf 6789077440436839301140) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 828744800177422358) (lf 10000343173)) (node (lf 4362313745) (lf 13690830883) (lf 4362313745) (lf 4362313745)) (node (lf 417835) (lf 7379517380278345973806) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 8707538817509052563464) (lf 1728667) (lf 1728667))) (node (node (lf 42334217805837) (lf 3539285) (lf 9076680879959936892964) (lf 42334217805837)) (node (lf 15772000427) (lf 7084333429808762830864) (lf 15772000427) (lf 15772000427)) (node (lf 565315) (lf 963880277192065096) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 9003074032256896827400) (lf 7315726437) (lf 7315726437))) (node (node (lf 44533509398543) (lf 878297594512916496) (lf 9002839867066505691184) (lf 44533509398543)) (node (lf 131403384938639) (lf 100066027552796) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663051) (lf 1044920335231418382) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 1153052355886694412) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118208171532423) (lf 1134993975838007326) (lf 1153051260133146692) (lf 118208171532423)) (node (lf 9002857885867424759972) (lf 783720896249823272) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 882806692436803640) (lf 16309215443) (lf 16309215443)) (node (lf 14020088513050675347548) (lf 9002758786880050085908) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2617368583) (lf 3522863) (lf 9002902903167637831702) (lf 2617368583)) (node (lf 88255274378863047984037892) (lf 15033172003) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389140541) (lf 117659421818926) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 747672310303211528) (lf 16980386013) (lf 16980386013))) (node (node (lf 112711552868493) (lf 3490145) (lf 8781695104366632828964) (lf 112711552868493)) (node (lf 97318390292645) (lf 8265006115321614434320) (lf 97318390292645) (lf 97318390292645)) (node (lf 97926681115943859833552900) (lf 123159530176596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 6789140486433576091660) (lf 16443547845) (lf 16443547845))) (node (node (lf 79724123619464) (lf 734173611149213724) (lf 8707908134668730171440) (lf 79724123619464)) (node (lf 35737416605713) (lf 116558702215196) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344237589254090412032012) (lf 747682760361295894) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943791) (lf 9002749776382260445198) (lf 16040943791) (lf 16040943791))) (node (node (lf 466965) (lf 783720904101576748) (lf 1099008059235991632) (lf 466965)) (node (lf 101717107957911) (lf 1008905279020367912) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470319301) (lf 127553751547984) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577847519) (lf 882786896194338836) (lf 16577847519) (lf 16577847519))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 9076843000750429503508) (lf 77978150488493595035746308)) (node (lf 846763051944411276) (lf 98966985883700) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1515577) (lf 7084333445201925619756) (lf 1515577) (lf 1515577)) (node (lf 14967038151) (lf 1108016360619688046) (lf 14967038151) (lf 14967038151))) (node (node (lf 2751602697) (lf 3375425) (lf 8560036937906308562980) (lf 2751602697)) (node (lf 1035923583015338118) (lf 9297861653864642740240) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4228309039) (lf 9298167918430513791028) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 8707691939896383438856) (lf 14967038111) (lf 14967038111))) (node (node (lf 81604190059559036492267526) (lf 3342703) (lf 7305739406784581795878) (lf 81604190059559036492267526)) (node (lf 8707709974640019669132) (lf 7895918118056491204636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 127007083520135) (lf 1062934733338279944) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040911015) (lf 7231952416195958210572) (lf 16040911015) (lf 16040911015))) (node (node (lf 1946329093) (lf 1008895937198424092) (lf 1062950674377605176) (lf 1946329093)) (node (lf 12282405043) (lf 7084360459103108497438) (lf 12282405043) (lf 12282405043)) (node (lf 52232238784527) (lf 90168208523300) (lf 52232238784527) (lf 52232238784527)) (node (lf 1135041812513980628) (lf 1153029266276384782) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1089541) (lf 3244303) (lf 9076536757075279380502) (lf 1089541)) (node (lf 2080612369) (lf 13087801408) (lf 2080612369) (lf 2080612369)) (node (lf 466985) (lf 7822338316140471222316) (lf 466985) (lf 466985)) (node (lf 778333) (lf 666607517010395144) (lf 778333) (lf 778333))) (node (node (lf 11476770955) (lf 3457357) (lf 828752496758816804) (lf 11476770955)) (node (lf 31338833158153) (lf 918813493921382416) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691389105) (lf 112163071557696) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876131) (lf 1153030365385375752) (lf 1876131) (lf 1876131))) (node (node (lf 783713206245908614) (lf 3506557) (lf 8707908129171172032550) (lf 783713206245908614)) (node (lf 97318524510375) (lf 1134992876326158364) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729796874249) (lf 1071941932861472780) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 9002902897670079692812) (lf 16040960235) (lf 16040960235))) (node (node (lf 1237015) (lf 878307491057238046) (lf 8781541999571487998020) (lf 1237015)) (node (lf 99517816152213) (lf 900806792127774750) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395921) (lf 828759092217905179) (lf 53331750395921) (lf 53331750395921)) (node (lf 135805189939383) (lf 6125057704176870785044) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 9002839852772854530070) (lf 11074117765)) (node (lf 794641) (lf 1135019264605519939) (lf 794641) (lf 794641)) (node (lf 1548459) (lf 105564793733166) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 6125057697579801018376) (lf 6510321749) (lf 6510321749))) (node (node (lf 81000834017453136398098436) (lf 3473751) (lf 8707755005684329529380) (lf 81000834017453136398098436)) (node (lf 1417261) (lf 7084360451406527102992) (lf 1417261) (lf 1417261)) (node (lf 1614019) (lf 123158724870216) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1153056753664835592) (lf 7315693637) (lf 7315693637))) (node (node (lf 3288473613) (lf 918813493921603600) (lf 8560172052492199690288) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 7822284264148849655836) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980235) (lf 698140415546802196) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930598604) (lf 6051207674188580175886) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 963857191810515078) (lf 98966985670696) (lf 1107994367903793222) (lf 963857191810515078)) (node (lf 9002857885867424645268) (lf 94563234840616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1744981) (lf 1062950677531951160) (lf 1744981) (lf 1744981)) (node (lf 114852565098911132447113276) (lf 792714903646765076) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4765048839) (lf 3309873) (lf 1071939182068891670) (lf 4765048839)) (node (lf 125906229502117) (lf 1135030262339436640) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094009373) (lf 7084369478396991160372) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 9002758780282980319240) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552966797) (lf 3309923) (lf 9003074047650059616292) (lf 112711552966797)) (node (lf 130303739125925) (lf 109960827043856) (lf 130303739125925) (lf 130303739125925)) (node (lf 125908377247941) (lf 138552827412566) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 8560027917512914272268) (lf 7449944167) (lf 7449944167))) (node (node (lf 96766755176584) (lf 107212853018652) (lf 9076861030542101807152) (lf 96766755176584)) (node (lf 11215908654132681342992) (lf 138548935098396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 112713566560397) (lf 891797948437413910) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986913395) (lf 7305658328797149446158) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269787) (lf 918828892922937388) (lf 140753863868496) (lf 1269787)) (node (lf 135802505339063) (lf 1008906378532012072) (lf 135802505339063) (lf 135802505339063)) (node (lf 16443416773) (lf 135250333057104) (lf 16443416773) (lf 16443416773)) (node (lf 140753462083774) (lf 1153029266679037972) (lf 140753462083774) (lf 140753462083774))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 1153051256911921172) (lf 1335429)) (node (lf 8117414155484147122316) (lf 12080144436) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362543159) (lf 95669054717996) (lf 4362543159) (lf 4362543159)) (node (lf 16577650839) (lf 630578719991365640) (lf 16577650839) (lf 16577650839))) (node (node (lf 110510650499207) (lf 3178821) (lf 6789194542823244169252) (lf 110510650499207)) (node (lf 31338833174565) (lf 6715326490739862650896) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575599) (lf 900819986267308086) (lf 12953575599) (lf 12953575599)) (node (lf 17248821471) (lf 7305793433487435923464) (lf 17248821471) (lf 17248821471))) (node (node (lf 81605370723245044590043142) (lf 3408249) (lf 8781478932684030279718) (lf 81605370723245044590043142)) (node (lf 61026184060967) (lf 774704900767809564) (lf 61026184060967) (lf 61026184060967)) (node (lf 8486466154191170060422) (lf 698136016963354636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 8781478918390379118604) (lf 1908841) (lf 1908841))) (node (node (lf 46732801187861) (lf 13087506460) (lf 8707908139066776682552) (lf 46732801187861)) (node (lf 8929043885775664726162) (lf 8264952079822667284510) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 52232104501263) (lf 1107975678689460260) (lf 52232104501263) (lf 52232104501263)) (node (lf 9298262528114529304756) (lf 140747018469390) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4630585349) (lf 3408153) (lf 9002758787979561713686) (lf 4630585349)) (node (lf 532511) (lf 109964249645128) (lf 532511) (lf 532511)) (node (lf 105565532897460) (lf 963864884029276204) (lf 105565532897460) (lf 105565532897460)) (node (lf 104576584825608356753915930) (lf 9002677715489687502856) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13624500363) (lf 3457359) (lf 9002839860469435924516) (lf 13624500363)) (node (lf 57728186064937) (lf 6641602564839673528336) (lf 57728186064937) (lf 57728186064937)) (node (lf 141300197728441) (lf 1135012667535769664) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892515) (lf 1098953083654373384) (lf 1892515) (lf 1892515))) (node (node (lf 1140973581) (lf 702640711203520528) (lf 9076861025044543668262) (lf 1140973581)) (node (lf 97318524477583) (lf 8264916049926136627228) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638012103) (lf 698140415144149006) (lf 15638012103) (lf 15638012103)) (node (lf 16040943787) (lf 1071933684510752780) (lf 16040943787) (lf 16040943787))) (node (node (lf 5838921751) (lf 107212987547678) (lf 1062957271447371844) (lf 5838921751)) (node (lf 134702859493557) (lf 9298077834343338311710) (lf 134702859493557) (lf 134702859493557)) (node (lf 12396644407632502259728) (lf 891809493645049904) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986815033) (lf 7305649324896429572116) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 13221798021) (lf 3309863) (lf 882787995705966614) (lf 13221798021)) (node (lf 319523) (lf 1335374) (lf 319523) (lf 319523)) (node (lf 1564827) (lf 9298059828740921819182) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 738665111048454152) (lf 6241820749) (lf 6241820749))) (node (node (lf 95118293049483) (lf 3391835) (lf 1153030367264423972) (lf 95118293049483)) (node (lf 59926672416805) (lf 9297969740255699828752) (lf 59926672416805) (lf 59926672416805)) (node (lf 1613893) (lf 117661435084876) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1152999579327774732) (lf 6778560549) (lf 6778560549))) (node (node (lf 5435957257) (lf 954842291477438480) (lf 8560181059691454447664) (lf 5435957257)) (node (lf 26941189365801) (lf 9298023790048298139676) (lf 26941189365801) (lf 26941189365801)) (node (lf 42336231399437) (lf 828747553519894548) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298226494919463764140) (lf 6493992582353198022670) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7896026205551422750854) (lf 10939383848) (lf 1153049061244076102) (lf 7896026205551422750854)) (node (lf 65424633258023) (lf 900815587817930792) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135043605) (lf 1044942876092203076) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153060609204256956) (lf 828743700665794580) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 1153049058022850582) (lf 13355786375)) (node (lf 1026919682161262724) (lf 16913031292) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953559213) (lf 105565196386356) (lf 12953559213) (lf 12953559213)) (node (lf 9298167940976408625308) (lf 7305703361494888349704) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 7527046286980976582794) (lf 3309929) (lf 1153055656032239652) (lf 7527046286980976582794)) (node (lf 130304007577765) (lf 9298077826646756917264) (lf 130304007577765) (lf 130304007577765)) (node (lf 7822338331541218279556) (lf 698134917183275016) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986864231) (lf 9076536751577721241612) (lf 7986864231) (lf 7986864231))) (node (node (lf 5570207763) (lf 783715955829489692) (lf 882806687403638840) (lf 5570207763)) (node (lf 97318524526737) (lf 900806791724859422) (lf 97318524526737) (lf 97318524526737)) (node (lf 130305886822541) (lf 1071941933532561430) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880275) (lf 1153012773601722382) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286299) (lf 1008900885470511148) (lf 9076861061328427384936) (lf 1286299)) (node (lf 100617327796375) (lf 12885426216) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330671253) (lf 1062977065811017832) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248821441) (lf 8781541973183208931348) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1335431) (lf 3326217) (lf 6789140491931134230550) (lf 1335431)) (node (lf 105014031999119) (lf 918841539252813888) (lf 105014031999119) (lf 105014031999119)) (node (lf 466999) (lf 100067101294636) (lf 466999) (lf 466999)) (node (lf 15101255893) (lf 6493893499862860808200) (lf 15101255893) (lf 15101255893))) (node (node (lf 900799099506311300) (lf 3342661) (lf 8560081973902582349860) (lf 900799099506311300)) (node (lf 26940786663433) (lf 8264852992934283558928) (lf 26940786663433) (lf 26940786663433)) (node (lf 12819292319) (lf 116560447045686) (lf 12819292319) (lf 12819292319)) (node (lf 876645) (lf 8781532959386884407304) (lf 876645) (lf 876645))) (node (node (lf 96216999387271) (lf 3539321) (lf 1153029267886997542) (lf 96216999387271)) (node (lf 34637770711055) (lf 864776894657396764) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729259987013) (lf 747682759690207244) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542600) (lf 7305793435686459179020) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117108525670533) (lf 89620801191966) (lf 9003074058645175894072) (lf 117108525670533)) (node (lf 64325255864357) (lf 7527091324072197799966) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644899552838074382) (lf 882796796832153638) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986798679) (lf 9076861011850404134926) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 2483200005) (lf 3473693) (lf 9002803823975835500566) (lf 2483200005)) (node (lf 6510092319) (lf 112163272900684) (lf 6510092319) (lf 6510092319)) (node (lf 499763) (lf 123156845821996) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 7231799291609604079624) (lf 1810587) (lf 1810587))) (node (node (lf 42333143932939) (lf 3244369) (lf 882795692287361060) (lf 42333143932939)) (node (lf 3154485291) (lf 774698305979777040) (lf 3154485291) (lf 3154485291)) (node (lf 1153027620231151800) (lf 9298122889031309770816) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 8781695088973470040072) (lf 1990851) (lf 1990851))) (node (node (lf 26939175854089) (lf 878288798419763216) (lf 828759093828583472) (lf 26939175854089)) (node (lf 131403384971431) (lf 8264952078723155656732) (lf 131403384971431) (lf 131403384971431)) (node (lf 13490495625) (lf 828747553117241358) (lf 13490495625) (lf 13490495625)) (node (lf 68726792478797) (lf 1153049057351761932) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 100615985488019) (lf 1008913529518686238) (lf 8781695121958818873412) (lf 100615985488019)) (node (lf 103915996881045) (lf 9298113863140357341214) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704933395) (lf 1071953478740197424) (lf 5704933395) (lf 5704933395)) (node (lf 206715971502136) (lf 6494001592850987663380) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 1543577607) (lf 3457325) (lf 1153029266813255702) (lf 1543577607)) (node (lf 1466531) (lf 14227767363) (lf 1466531) (lf 1466531)) (node (lf 855787295240175770) (lf 954858784151945262) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241755165) (lf 9002749773083725561864) (lf 6241755165) (lf 6241755165))) (node (node (lf 95117487743109) (lf 3318163) (lf 1098968476817162276) (lf 95117487743109)) (node (lf 90671650296583557193433100) (lf 7379562399781945344016) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926681115943860034904130) (lf 14362001486) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241445) (lf 8707538819708075819020) (lf 15638241445) (lf 15638241445))) (node (node (lf 97316511015053) (lf 10939924496) (lf 1062946276331094064) (lf 97316511015053)) (node (lf 26941189333009) (lf 7822338307344378200092) (lf 26941189333009) (lf 26941189333009)) (node (lf 59928820162573) (lf 1044920335634071572) (lf 59928820162573) (lf 59928820162573)) (node (lf 1648378493627318318) (lf 738668409583337486) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 188425) (lf 123156241842216) (lf 1071984262045827152) (lf 188425)) (node (lf 93696104730989123407855638) (lf 864790088797028392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509764628) (lf 1044943975603830854) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17249001711) (lf 9002839851673342902292) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 11208417415) (lf 3506487) (lf 1153052356557783062) (lf 11208417415)) (node (lf 88858040197222780681601030) (lf 6420169578360718196752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12685058205) (lf 109963242962996) (lf 12685058205) (lf 12685058205)) (node (lf 6510338079) (lf 8781442887394336833544) (lf 6510338079) (lf 6510338079))) (node (node (lf 25840603766799) (lf 3195245) (lf 792724799251415078) (lf 25840603766799)) (node (lf 103915460010125) (lf 117657408552976) (lf 103915460010125) (lf 103915460010125)) (node (lf 1630279) (lf 738675560167014408) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 8560036924712169029644) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013707411) (lf 878307490923020316) (lf 9002893914660080746552) (lf 12013707411)) (node (lf 105564995961004) (lf 6420241643651337650206) (lf 105564995961004) (lf 105564995961004)) (node (lf 1062962225558880396) (lf 792723704772952100) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389566565) (lf 792711605111881742) (lf 8389566565) (lf 8389566565))) (node (node (lf 1286173) (lf 13087637548) (lf 9076870070726705397868) (lf 1286173)) (node (lf 135802505322663) (lf 13422362664) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 140753058881640) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 1044916484390387732) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 8707908119275567382548) (lf 90119)) (node (lf 51129237020685) (lf 107214061289518) (lf 51129237020685) (lf 51129237020685)) (node (lf 9076626847213796245654) (lf 14362001448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430134471) (lf 1108015258960576620) (lf 14430134471) (lf 14430134471))) (node (node (lf 2751537159) (lf 3506491) (lf 7231871364596804927524) (lf 2751537159)) (node (lf 127005875364007) (lf 702640711941718032) (lf 127005875364007) (lf 127005875364007)) (node (lf 9298023808193998979228) (lf 116560312827956) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843423) (lf 7305739390291907379208) (lf 1843423) (lf 1843423))) (node (node (lf 43433863536651) (lf 3244399) (lf 9076590809066900946982) (lf 43433863536651)) (node (lf 8707709976289488486564) (lf 7084261378811794538524) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 98531217821732469624815622) (lf 891797947497889800) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 792710505600253964) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 954848888547205148) (lf 9076689898154307928120) (lf 1220629)) (node (lf 1466419) (lf 7084333437505344225310) (lf 1466419) (lf 1466419)) (node (lf 44535523139599) (lf 891802894427799588) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104664576213) (lf 8781478919489890746382) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1335443) (lf 3326221) (lf 8707601875600417259542) (lf 1335443)) (node (lf 999903581552459918) (lf 1008913531800387648) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 466997) (lf 7527172396562072010796) (lf 466997) (lf 466997)) (node (lf 14363033800) (lf 6789068426640514777096) (lf 14363033800) (lf 14363033800))) (node (node (lf 1006739467) (lf 3293511) (lf 1153018272636338212) (lf 1006739467)) (node (lf 31339370061861) (lf 819734300642836496) (lf 31339370061861) (lf 31339370061861)) (node (lf 1581121) (lf 918839882334961728) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 8707754990291166740488) (lf 1925349) (lf 1925349))) (node (node (lf 711647915559436422) (lf 3416479) (lf 1062940778772955174) (lf 711647915559436422)) (node (lf 91277957943850287122169870) (lf 963856087935942684) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729796874309) (lf 85221547048972) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 891789697402585100) (lf 1925227) (lf 1925227))) (node (node (lf 954862087519248530) (lf 810737553727979550) (lf 891820483728162884) (lf 954862087519248530)) (node (lf 101716973740197) (lf 8265006123018195828766) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412305) (lf 1071947981182058534) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577781975) (lf 675621313334919188) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 8560117995003019984918) (lf 11074084997)) (node (lf 6509797393) (lf 13691543628) (lf 6509797393) (lf 6509797393)) (node (lf 94905178124558540946620442) (lf 7896026214343152943150) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 8781325793804024987656) (lf 1663131) (lf 1663131))) (node (node (lf 80999653353768227677749252) (lf 3359063) (lf 1153029267752779812) (lf 80999653353768227677749252)) (node (lf 11745452171) (lf 783705505234534416) (lf 11745452171) (lf 11745452171)) (node (lf 581699) (lf 116561655005256) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 9076861008551869251592) (lf 7852597349) (lf 7852597349))) (node (node (lf 1140957193) (lf 864780748316999696) (lf 9076626843361478115376) (lf 1140957193)) (node (lf 7010555477762724118670) (lf 7379562406379015110684) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5302231115) (lf 1062934733740933134) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590605) (lf 6051198666989325418510) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782210711) (lf 94568939094056) (lf 1044943972181082182) (lf 118209782210711)) (node (lf 9002857885867424759956) (lf 864785690750451752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 891813891691561016) (lf 14430134419) (lf 14430134419)) (node (lf 14020088513050675347516) (lf 6789194534027151147028) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4764852231) (lf 3178801) (lf 1153030366324899862) (lf 4764852231)) (node (lf 88255274414891845003001860) (lf 15033720928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094074925) (lf 123156980039726) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 8560036922513145774088) (lf 15101304989) (lf 15101304989))) (node (node (lf 95118293049477) (lf 3514795) (lf 9003056033251550101540) (lf 95118293049477)) (node (lf 97318390292621) (lf 105562780467216) (lf 97318390292621) (lf 97318390292621)) (node (lf 117111747322053) (lf 9298167936022699835476) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 7231862344203410636812) (lf 16443547813) (lf 16443547813))) (node (node (lf 792713258540826760) (lf 711654507528044572) (lf 9003056039848619868208) (lf 792713258540826760)) (node (lf 35737416572945) (lf 117658213859356) (lf 35737416572945) (lf 35737416572945)) (node (lf 100344827939109294114947084) (lf 792718756635082774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 9076536752677232869390) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825377289) (lf 810742501865848876) (lf 1108015258624950352) (lf 3825377289)) (node (lf 135802102669491) (lf 12080021544) (lf 135802102669491) (lf 135802102669491)) (node (lf 117112149942421) (lf 129752774836304) (lf 117112149942421) (lf 117112149942421)) (node (lf 140753999085790) (lf 8560172037099036901396) (lf 140753999085790) (lf 140753999085790))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1153049057888632852) (lf 1106053)) (node (lf 990878240020267148) (lf 954862082686738484) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35737953558581) (lf 7527055302971760164908) (lf 35737953558581) (lf 35737953558581)) (node (lf 14967038103) (lf 6124949611188743929864) (lf 14967038103) (lf 14967038103))) (node (node (lf 4899086345) (lf 3408193) (lf 8707610890496253411364) (lf 4899086345)) (node (lf 1035927981061849222) (lf 711647908646338576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4228309023) (lf 138550545711156) (lf 4228309023) (lf 4228309023)) (node (lf 1826975) (lf 8781478916191355863048) (lf 1826975) (lf 1826975))) (node (node (lf 81605370651179753903570950) (lf 3482023) (lf 828753596270444582) (lf 81605370651179753903570950)) (node (lf 8707709976289488437388) (lf 8264852999531353325596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1035945575462789314) (lf 1071941932593037320) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781959) (lf 828739302619283468) (lf 16577781959) (lf 16577781959))) (node (node (lf 3557007381) (lf 1008913529384468508) (lf 1071957873766563896) (lf 3557007381)) (node (lf 12148170899) (lf 7527082316872943042590) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806735) (lf 1044925283906158628) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135041812513980596) (lf 1153030365788028942) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 872488965) (lf 3293455) (lf 1153011674626949142) (lf 872488965)) (node (lf 4362330141) (lf 1135012667535679552) (lf 4362330141) (lf 4362330141)) (node (lf 106115288719541) (lf 7896125292435443646508) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 8559955857719852957704) (lf 761939) (lf 761939))) (node (node (lf 13624254603) (lf 3490125) (lf 8560118002699601379364) (lf 13624254603)) (node (lf 57728185999397) (lf 79170072018960) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197744825) (lf 9298077853035035983936) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925351) (lf 1044909887320621064) (lf 1925351) (lf 1925351))) (node (node (lf 783713206178758790) (lf 3539325) (lf 9003056034351061729318) (lf 783713206178758790)) (node (lf 97318524510351) (lf 6641602571436743295004) (lf 97318524510351) (lf 97318524510351)) (node (lf 13490512069) (lf 1098963530625744908) (lf 13490512069) (lf 13490512069)) (node (lf 15906726091) (lf 1153030365653811212) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080563219) (lf 918821190502998046) (lf 9002902928456405270596) (lf 2080563219)) (node (lf 134702322573477) (lf 109961766567966) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396644407632502292552) (lf 828759098861748272) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1112522164304265398) (lf 6493992585651732906004) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 9076626829067826954262) (lf 13221601413)) (node (lf 794689) (lf 116553870327875) (lf 794689) (lf 794689)) (node (lf 1548443) (lf 900815588220796974) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 6493992579054663139336) (lf 6510321741) (lf 6510321741))) (node (node (lf 86321394720907) (lf 3490135) (lf 8781541981979301953572) (lf 86321394720907)) (node (lf 24741897609229) (lf 7527082309176361648144) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630403) (lf 138551887888456) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 6051171644292049518604) (lf 7315693605) (lf 7315693605))) (node (node (lf 5435957261) (lf 918841536031588368) (lf 8707746005082144538672) (lf 5435957261)) (node (lf 8781505959783715618958) (lf 7896071240443822080028) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1053954476615417994) (lf 738675560972320788) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1135037413930598572) (lf 6789077437138304417806) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 963870386419851410) (lf 109964249595944) (lf 140750776565830) (lf 963870386419851410)) (node (lf 1499191) (lf 954857684640038952) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 1071957876786708536) (lf 64327135158341) (lf 64327135158341)) (node (lf 141304224719085) (lf 8560081965106489327636) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9597689991) (lf 3326257) (lf 140747555340310) (lf 9597689991)) (node (lf 810742502000967812) (lf 1135030264486920288) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8389107757) (lf 100067638165556) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 1153012773199069192) (lf 16980353229) (lf 16980353229))) (node (node (lf 6346382602072256233604) (lf 3178857) (lf 9076861023945032040484) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 918813494055895056) (lf 130303739125901) (lf 130303739125901)) (node (lf 117111747289221) (lf 138553498501216) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986815079) (lf 8707601870102859120652) (lf 7986815079) (lf 7986815079))) (node (node (lf 1204243) (lf 774708756574732316) (lf 9076870037741356564528) (lf 1204243)) (node (lf 11215908654132681310224) (lf 774706000279437342) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 130305886871693) (lf 85222218137622) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577896691) (lf 747675608838094862) (lf 16577896691) (lf 16577896691))) (node (node (lf 237595) (lf 918841537910636588) (lf 140753998102608) (lf 237595)) (node (lf 101717107859607) (lf 954868679756480552) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295802005) (lf 17180524571) (lf 14295802005) (lf 14295802005)) (node (lf 135255903944894) (lf 891794095449096212) (lf 135255903944894) (lf 135255903944894))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 1153055654958497812) (lf 1597573)) (node (lf 1302559) (lf 954863182198366262) (lf 1302559) (lf 1302559)) (node (lf 4362543159) (lf 7527082324569524437036) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164759) (lf 8707493781512778776584) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 110510650499205) (lf 3195205) (lf 7231916400593078714404) (lf 110510650499205)) (node (lf 22542605918217) (lf 7084261372214724771856) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575583) (lf 109963377180726) (lf 12953575583) (lf 12953575583)) (node (lf 17248821469) (lf 882780299124572168) (lf 17248821469) (lf 17248821469))) (node (node (lf 87420906365067) (lf 3424633) (lf 1153022670817132582) (lf 87420906365067)) (node (lf 61026184060943) (lf 783712100156768284) (lf 61026184060943) (lf 61026184060943)) (node (lf 1035945575395639430) (lf 698139315498287116) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258185) (lf 9002839847275296391180) (lf 7047258185) (lf 7047258185))) (node (node (lf 99516339626131) (lf 1134996726765027356) (lf 8781695115361749106744) (lf 99516339626131)) (node (lf 1482805) (lf 98966650126366) (lf 1482805) (lf 1482805)) (node (lf 61028197523471) (lf 140748495478820) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135041811574325428) (lf 8707908115977032499214) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1409392645) (lf 3424537) (lf 1153012774138593302) (lf 1409392645)) (node (lf 794655) (lf 13423370312) (lf 794655) (lf 794655)) (node (lf 12416630964) (lf 11543363628) (lf 12416630964) (lf 12416630964)) (node (lf 1827037) (lf 1153002877594271752) (lf 1827037) (lf 1827037))) (node (node (lf 7453250302387237781643) (lf 3539279) (lf 9076626836764408348708) (lf 7453250302387237781643)) (node (lf 57727649128457) (lf 6715389541134645952528) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197728433) (lf 116561118134336) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990891) (lf 1107960283043332104) (lf 1990891) (lf 1990891))) (node (node (lf 26939175854093) (lf 878287698908119056) (lf 1153051258119880742) (lf 26939175854093)) (node (lf 131403519221927) (lf 94568469331996) (lf 131403519221927) (lf 131403519221927)) (node (lf 13490512009) (lf 738675560569667598) (lf 13490512009) (lf 13490512009)) (node (lf 15772246187) (lf 1107962482066587660) (lf 15772246187) (lf 15772246187))) (node (node (lf 47832446984211) (lf 954849988058832926) (lf 1098986069003206724) (lf 47832446984211)) (node (lf 101716973625493) (lf 963857187447881758) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396644407632368042000) (lf 96767425773616) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7852597305) (lf 738671708118220820) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 7231862348606289805445) (lf 3326247) (lf 8560172038198548529174) (lf 7231862348606289805445)) (node (lf 1351843) (lf 639043) (lf 1351843) (lf 1351843)) (node (lf 1466539) (lf 918829986730311726) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 8560027915313891016712) (lf 8389369941) (lf 8389369941))) (node (node (lf 112710479093899) (lf 3440987) (lf 1044925280483409956) (lf 112710479093899)) (node (lf 59926672416781) (lf 7084369458605781860368) (lf 59926672416781) (lf 59926672416781)) (node (lf 46734412161093) (lf 123158993305676) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 6051198665889813790732) (lf 15906709733) (lf 15906709733))) (node (node (lf 44533509398537) (lf 963849490866397200) (lf 8707755012281399296048) (lf 44533509398537)) (node (lf 35737416622125) (lf 7527172387765978988572) (lf 35737416622125) (lf 35737416622125)) (node (lf 51132727140421) (lf 882790749048438804) (lf 51132727140421) (lf 51132727140421)) (node (lf 1135037413527748780) (lf 6789140487533087719438) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 188437) (lf 13086867496) (lf 9003074066341757288518) (lf 188437)) (node (lf 65424633159703) (lf 918829986595848232) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879364) (lf 1062957274601717828) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153060609204125884) (lf 8560117993903508357140) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 10134610055) (lf 3408183) (lf 8781713111068560949270) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 5829873768000938803216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559197) (lf 9298023803242437673012) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 792708306576998408) (lf 1826911) (lf 1826911))) (node (node (lf 7527046286980775231620) (lf 3342697) (lf 6789194543922755797030) (lf 7527046286980775231620)) (node (lf 103915728511117) (lf 9664315408) (lf 103915728511117) (lf 103915728511117)) (node (lf 8412634141899923931268) (lf 698136016694919176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 1153011673955860492) (lf 7449927751) (lf 7449927751))) (node (node (lf 3422740499) (lf 810737553593761820) (lf 8560172056890246201400) (lf 3422740499)) (node (lf 106114751783057) (lf 918821190502776862) (lf 106114751783057) (lf 106114751783057)) (node (lf 130306960629901) (lf 1098963531296833558) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577880243) (lf 6789194530728616263694) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302683) (lf 1008913530458210348) (lf 1153052362060709992) (lf 1302683)) (node (lf 135801968418983) (lf 918844280247222312) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 1071984265065775208) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224555201) (lf 9002902902068126203924) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1597575) (lf 3522827) (lf 7231862349700968775702) (lf 1597575)) (node (lf 122606218043535) (lf 107215269249088) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362543157) (lf 7527136367765052981292) (lf 4362543157) (lf 4362543157)) (node (lf 14430150857) (lf 6789041405042750504968) (lf 14430150857) (lf 14430150857))) (node (node (lf 109960357789828) (lf 3162439) (lf 8707655926492527198244) (lf 109960357789828)) (node (lf 57727649128487) (lf 86871082516496) (lf 57727649128487) (lf 57727649128487)) (node (lf 1564855) (lf 117659958689846) (lf 1564855) (lf 1564855)) (node (lf 827427) (lf 9002893888271801679880) (lf 827427) (lf 827427))) (node (node (lf 96217938927759) (lf 3187075) (lf 891803991053746214) (lf 96217938927759)) (node (lf 61026049777679) (lf 900805692213231644) (lf 61026049777679) (lf 61026049777679)) (node (lf 40136939708425) (lf 792718755963994124) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638249700) (lf 882782498147827724) (lf 15638249700) (lf 15638249700))) (node (node (lf 117110136348821) (lf 107212987236382) (lf 9076861034940148318264) (lf 117110136348821)) (node (lf 64324987297813) (lf 100066161770526) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523156041) (lf 891803996086911014) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986798647) (lf 1153051256509267982) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 1153018271696814102) (lf 4630683653)) (node (lf 237585) (lf 954875276826345539) (lf 237585) (lf 237585)) (node (lf 499739) (lf 138550008840236) (lf 499739) (lf 499739)) (node (lf 1827019) (lf 7305586267904576503816) (lf 1827019) (lf 1827019))) (node (node (lf 24740957921293) (lf 3375445) (lf 8560172045895129923620) (lf 24740957921293)) (node (lf 3154468875) (lf 7822194185559232315408) (lf 3154468875) (lf 3154468875)) (node (lf 1153027620231151792) (lf 123158187999296) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990819) (lf 9003056017858387312648) (lf 1990819) (lf 1990819))) (node (node (lf 44531361898505) (lf 774708755769425936) (lf 8560118009296671146032) (lf 44531361898505)) (node (lf 131403384971407) (lf 98966515908636) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595131529) (lf 882790748645785614) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 9003074034455920082956) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118208171532435) (lf 10940039198) (lf 1153049061109858372) (lf 118208171532435)) (node (lf 134702859460757) (lf 117658348077086) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150867) (lf 1098975076504469552) (lf 14430150867) (lf 14430150867)) (node (lf 1024123) (lf 6789149498030877360148) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2617319431) (lf 3359023) (lf 891795194960723990) (lf 2617319431)) (node (lf 1351717) (lf 1135023662652096579) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 1008901980485697582) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 1153011673687425032) (lf 8389369885) (lf 8389369885))) (node (node (lf 112709673787525) (lf 3375457) (lf 1107975676206120996) (lf 112709673787525)) (node (lf 90673421238059478307651620) (lf 7527136352371890192400) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 97926090784102505085681668) (lf 15033172046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 1153003977374351372) (lf 16443613413) (lf 16443613413))) (node (node (lf 97316511015049) (lf 9664225296) (lf 1098975073886928944) (lf 97316511015049)) (node (lf 35737416622097) (lf 112160655638556) (lf 35737416622097) (lf 35737416622097)) (node (lf 51132458639373) (lf 1062934734143586324) (lf 51132458639373) (lf 51132458639373)) (node (lf 13503516619794991923246) (lf 8560027918612425900046) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 466967) (lf 1335336) (lf 1099005860212703312) (lf 466967)) (node (lf 93696104703966975552176150) (lf 900818886352863272) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916741) (lf 1062958374113345606) (lf 14295916741) (lf 14295916741)) (node (lf 17249001695) (lf 9076626827968315326484) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 13355901063) (lf 3522871) (lf 1153055655092715542) (lf 13355901063)) (node (lf 88859811084653856798556166) (lf 6715317483540607893520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16980091061) (lf 9298059832039456702516) (lf 16980091061) (lf 16980091061)) (node (lf 6376054863) (lf 9002803816279254106120) (lf 6376054863) (lf 6376054863))) (node (node (lf 43432789811215) (lf 3244397) (lf 8560081975002093977638) (lf 43432789811215)) (node (lf 130304812884133) (lf 123154966773776) (lf 130304812884133) (lf 130304812884133)) (node (lf 47834058006599) (lf 747682759421771784) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 1153012773467504652) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161191059) (lf 918841536836894748) (lf 1153029269094957112) (lf 14161191059)) (node (lf 97318457409680) (lf 7084324430306089467934) (lf 97318457409680) (lf 97318457409680)) (node (lf 1062970472097464460) (lf 828752501791981604) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8389566549) (lf 8560081961807954444302) (lf 8389566549) (lf 8389566549))) (node (node (lf 1946329101) (lf 1135001675037114412) (lf 1153052362329145452) (lf 1946329101)) (node (lf 135801968320663) (lf 112155421147176) (lf 135801968320663) (lf 135801968320663)) (node (lf 12617996332616565440534) (lf 1071986464089030764) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3195139) (lf 1062930883168305172) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p39581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf3c47452439faa3fbc7e08fcd1fca10d426386f104aa0a7c03686c90a3a0f3c92184dc9e432c4411a8b52901f1ef448a891b1012203c49288390f8e4bdc21a840b035a3c847988ffd03fe2db2790cb6d03d607fc7908f290a36063c63f52f7a3063f5c788918b215e45dc89f911103fe146c1498b1ea5eb1b7c17f845d0ee60ebc3c740eba4160c1423d84750f2e1fe42f886230e4a03aa921d2430501200644b880125e323c438d52ed847e2db23e3c7bf0f8d4b96573824115153e96038809a81d710ec0508fa503d24b943da80eaa5cb07947174fa581423e9484a8f01227a44fc7e38e7122720ac40ff8529163d3e960508fa51d16078c7eb4fa5a5da3c3c7ea8e8922ea07fc15b852b163d2aae0a3815502a63c1a2bbc1e303ba07a47d245179c76075c71340eb9d6e4bb474040d98fc21b7c3e7874d0e9e482c07282fb01d60c042b780d90aee0bbc18185170c924b942f0878c8a2f1f8c3ee81f90a2e1ac435e86bf00561c7c555807300de4bd2555c1f725e201e403e80810a862aac6dc8d8f1a1635c46a2815305524be2978d2f725e201dc97a52f188b2102c5558dfb1b72363c6d18d0b1ae2054c14992f0a5f3086454752f78a8601ec97ac3470ed11f163df87c4a5e735740f181d71a1601c46b84cf9a5e633ec0eb8cf8a5e7078c0ee8d4ca5df1efc23587c68a2f11643c6878f0be2145c1e14aa78e021c7228bc517085e1fe4311872301424bba28bc1f903ee1f7421c87f525ee145c35986b50ece1c04385802b02562a9c038854325df4bd4555d2ef1b6e374c6c58aab1a112a9e0fb92f325fa4be46f68d8b1ade36846a182ab07ae050455352fd9aa64bee0eb8d66a5f305645458a9f04622bfa979cd5d03ae35c228bd2f703f207dc38f92f90d82007404c81cb25e6150c30f8516a5f307e40fb801f099e02640e5854325e54bde12c870d0d82007c14752f38e46028497992f59aba078c68552f3a5e64bbe9768d7d1b664bbc68052f39b6e37b46c58d091ade3684155815325e30f5c5534aab8556054c2958aaaa5df149c0aa82b115554bb60ac8aed0e322ac2975c3ab08b94ba614f8b2aa5cf1314364852709c11dc6174845c8bcb1f3c36f856b0ae21f8432487710bca1e32972c7710c9100f61cd86cb007a099a971c78b0fad4b8625292da81f31a3c25287ec81eb03d400880f8a5bf1a2c3d587eaa5bb11bc39f87caa5b707dc11252d989321a1c3fa87eb0e1211e433287d90e5a069a969c68725a54b5e160837306994b563268692a5a71fd4968c4990fd94b3e1198b10898708fc1258b50835719bc3ec41a78fae1f643b786df0d81002e0d380130355001600580050ab60322260c257008e1b9c1dc82748147130c22484c08143028c00780a0a59b01c405052cb80a613d23ffc00d10021ffa964c7330a9d4b1e30b8648a58701fc96152c586e6492a41bc919106d4b0e26786190e1e145a960c4a30fdd4afe36d84f2a57b1b2c13252bb84b20fbc14752b98be218922f9c5e50be6192295bc707051d4ad612c870705194ace334857ea5630e3420152af80a606a2956c0530bee06a2955c02103994aa60bd81d0a54f133412b805500554a962df8648a54723bc482c91f120935266a48648a5431ba402a84f6a53f237444d529d9242211a94dc76f0f5d4a663829294909b05f422e4333900e213205bc1fb016d0cb6199832d08b945be37686ef22dd4a5e2678510a52b133c28952938e161c4c1a4528d899e4a32948c2910e1a4a3e38887eea51b1c4c289528b8e220a3a944c25905214a1e0c081caa50b05ec0e552098cce4822941c19d033200aa940c18108b949fe387927d899e145a93dc4cf0e26145a932c1f524c949e623b84be904b2444412527799ae1fd4656526383ea498a93accd70fe23362458c931116123fe48888fea4e71dbc3c652718cc615ea937c66508fe1f62936c921112d231e389828e8013002400086cd0e82138447f8911113122d649888c6901b203445a485b924e216a935d21111c1233e47388cea4d3202c4655267919e239c43e525d83ea4972932c67124c711dc109526191362374425525f88ea4912905c671241549763399256a4b7225c49088f0a4b307dc0fd8126a4af121410952558f0211ac3e452538e5a1d3a928c873123224a243cc80b10f20f72927c2c106911c9636c878f0d621c72391c7230d4a1c92926c83f1259492e23a84baa47311a491c524981d2084a923c25b04ba1172922c2c10615490e427891f112949065768365185148fe2a68648a47b120c3a587daa43b1efc90e523b80ee049a409c81310ea0f7291cc7bf0cbe1e043e4521f8912487a91bd223095548d60918226a467060c1124871924e21c2918c4d109a61922917c76f0f2148b62dd85daa45716ec3005229871a489e160847b08b948963df84210f0212ac3e39223a422223a5a3c23f168d2a0e120824b15054886109820f08fa06a290fc38907b9487632f87c8a4371c0490cc6d90e39485e37284f891d309941408891908a04b648f884e825704ac00c812c902320444484865902221923fec7fd11d21a8a431c90f10c5217e498885ea42b05ec015521383ee089a908c9271249483e0378126908724c4421520d88e612ea905c1f501da48262408212907f203c41f421183ea0842903c54b0af1481639c845b0c91) (ReplayFast.packedGroup 6 0x436a9e9c4c70f5e1f742fd90db0dee141a9e8c4c704aa1bfc1408507079e17ec3d753cf862204ba9e6c6ff04aa131c40b881d1036248444588dd11d622a442a850704fe17ec18887af0d6e1dac3b486a30e52436a9e5d0db27931f7487053c7866e4ad29e2c91f11de1c6a9e1c4a527831a3c96d53bf801e007c37285ed09f14ef62f781a4a777207444593b991ee1c6a17bc2f705ce11729dbd26d11414ed6007801b276717c41dd81a8a76312e487053af8f5e1c2496953ad91ba21529d5c63f0af14e669cc87dd21bd183e30793a98c1619229d3c80f11dd4da617b820b26d14e9618a827ea7471d3c9d0c6b70f194e7e040928ca73b1dbc37286c0a7371b942f685e4a42f133490b539987ae4e029cbc033005e3baa9cac6fb0bfa141a9c9c8dd10354e46038809e88131c3c03a8514880f101c2288408807b094c01e538f8f1a0e443c8538184aa4e029c6c255062609fc086938b90a64e26488882ca70f184c28a53858026003c0e55383801e07329c0c6f300d20a029bfc4cf0a1d4df62a080a0879b01ec28943c9879a112c1e448c78102231a9bdc6110a1d4de624f87ea83a7010c04c801901e5073e0e9801b039d4dde12b804d04dd1e5e0bd81a28f231e5c35487908eaf008406b92208ea71d5c3538752a6eb198c2c1537392562176487885c99731e043c18cb8a6e3083c0bd9220a6df0af4193536d8dd209da9b5c5e70c914da605580eea6cf1dbc3c74227889e11243448226a6cb0fb41f3845ca6c712742508290a6c308cc1258ba8a6bf126c200535d82f607329adc88b11ed4d663709252a6af247c44f932284cb094c01c82db04c94cde0bd81a89da33b4499b8ed3029a3df29aac0ab02514d4e05580f2a6a31a3c113534f8ede1e4a919c1f7246619229a6c19926794d2e119824d17814d263888290a5af125496b534782520b0c055830ca68b1334330866309f54d0e23a9281893212fa112d28104494cfe126933e9113111c4498888a683133437284fb0cda17dc108533f846608fc587533d8cda084299dc233049a092c5d3533983ea084a261c24d09854cde0a081351e0d4cd60fd81f501e14cce0558126a2bf457c8ad4ed18286053c0ac8ed0a663096c161802aa65f1ec46f5530580c24c12996c0af0a9d4cae24a84baa6530c443b453278dfe4c8a992c70d0ed14c8e2638504a6430e3422e531f8286388298ec2590e1a1b0298dc12d10294c660c1860b0b954c5e2919300a62b14fc38e53138e1a01cc1464afb813e0284037816895ab0c4c5634ad195f62b543bf8ad095f71e043c18afaa623024c423c847261f248440b486b922221aa986c71b04fe4c2e09688eea613247c433530181d64c040495307901e22e2982c4c70a0a024c981c89f2603247c40a52ff8036008409352f985820d1a97bc5d722c324a4461c9191185457e8af87b122c11796266853d009213e2075c4c704aa213c44f82810f42141a06cc6df0f9e1d3406c85750e9e482c07587f50bca17b43c686b125ee4be43b452fd8a761c7297cc1f706ea4b3a97bc5ed08b6113c0fb84cd060a015427c853d02da4b3e9728ff9847e4b3a075c575241603ac2f24925924a3c661268a8b04622a7a492cb6b15fe08b45e048098e021c7a075c45b08b207e43e787f908ea126436f85ed0f2e03ac25d82f507861dce02981a481d711d41dc84b90609036636f87cf0e9a1d3c905877b0e761f843ee87e301b20f4c07582f905d2491c22e87730f1a1e3c2f485f107560e3491886c10e021c2c40487f506f23fe430f8925085a3c645b5824d15153c6697c92f71e3207fc7ef52f99e1e07fc7ea52f7a5ee1e846508c9b0b4e2b6a97bcceb15fa169c66e4ff99ff24bdc492c92516554bde20d92f716b233341238aeca5ef1c648c1918b0a3645da7fccca1168a091c56d48098ff2187431188091f8710ac20e8c9290133fe45a28b6716b22d8c27f87a1230d03ae36f87cf0e9a03641e9874f24161dec39d875901d60aec226845705820bb43b486b10f1a1e3c2f883c310123f0a921c25324c209a2806c6230ff1219624584aa901320243fa842f124a08fc1218aff19de319c6508169201a123413d80fb10c924961218c08901310343fc8623248640344928809122a1ef412092f5994a1c645fa4ff99ff22024492900d24870904660500d8cbe1f127fcc9150f723fe43d0824119253fe61208cba9f873f0c595491792521ee4405c80b122d3f0e2068fc30ff2188c7fc87bd122a20244928b6d16a6400e23287c69ff31c645ac4fc3881a1fd42178b6b1e6e249440489150f721ef438c8b59168a187c3d08b669e6f2db478ec6510f8921964978865065523a626284e08a03131c280480f923e227a1e9c63d0c8e15ea075c0d90fc61f7436f87cf0e9a1d3c90582cd0aa21dec39d92f5060a03ac225845f08f611d40b681690f1e1e5c3fc808500de1ac435e85cd0be2187431185150e4a1da408f834507a5201e403889c87a7203c206840311d23c740f28fe71f723fc48068fcf1f86146c15383d317d53c760f28ffc91d31ed479088e9200607fc79b48e99e3a07fc97b8ff8901f203c79088e91e3a07fc97b92431fc53c7678e92f78a423c9a78ecf1d2487149c793cca5046a2eba78fc25304c923a692181ff1e1e3c1c77d8f1f1dd63c9c21a8255053e1bcc03686c9007e)) (q (ReplayFast.packedGroup 6 0x241a9f9c2d70d9a1584a0a5309a6120daa9f0c12f06220daa9edc045013d4ec636d93b0a1af1a1c34c4089a1ae02249e6c5190e454ec62f793cca6a31c1c38e48819262220422353018db64bf2044d0d72826435ca1480888e4f4c042f290bc8113435c044944d1caa513c84590c90dfe51549f9909b00ee016400e800f003600640f18fb7276a437439393b091371abc38f476d8c2a4d440e747279caa4f6c37f8255098e362c1e783eb07e60f9486f876d28ae10bc25981a9034611742f5930127c2084c44d82f711ba23b442a86a305061c9c18882caa8af3d7437f82551b1610ec1d9845d28ae0a0c42b888b1152512486d870106621cd43b454579b160c441c1837d05ee05929f9c0771eba016414e813d27e64f5e12a829d27ad51569fc8e54a8a712e41c153fd8e064ff2a27d44f1ca951462cb94352891513e03e93f8a89b1dc4038902303be42b23b8c7711ca9512e36b93f6a7c34c049f054498dee165c99154478d6e1da2485c90b0ec5511626787050a72144aa21c259118d51060228098a87f08647ae543d83ae3eda044d0d7011250a472a543b899a13e2a1cc06d02c2057c7758f5d014e165c18f9437a64650d60889433a712228aa18c66d041d50be38f942d8d4e1da2a15c457068d50a62a08722a7fb4ff43d754278086027a984d309109d509613f831527a9508e22683469063124c200844b09750a4648f88308113435c148808887a30f44140540b899a013ca0553018bde17c498090bca8430ecc21d541f8c2a0fcc0e7541d877617c43c9541b865e1172a0cc3f30871505e1d983a908b9505639487408523023414854138a6a1c8a148c2912192077481193878e0a133c29a9386a81f0cd495a53ff8d661ad40154291a7fe437c03082912116503481182550df604c46c58153213604ec0a38f5d1dd602ac0f481e3215a3edc025936902f6503ca0988a6a81f131c283940f0bf6087409481d1065e0f9422e541391ba215413f9411862204a2a07c4c70a0e17ec9558126a81b131c1eb93950eba4eb69d688a685230a4495a833502763d72a05c57509ed501e2b9856d0c914ffe0f481e303ba42b47db902327fe4fb2806c61503a10a460a9909a8113435c0448291280e422ca0594010d620a7484d82a1215a502c39186c30a7642f436890dd201a4382174c32f05d202c4165500d89724032a05d0d90d9a502485e54078d864fba980c6d121b90a469f3869b2192018414886c30e3d1dc60f490ac85231c1c381908b21be4f6c9804089a1ae0a4404486d70ee24fee382871e8ee302249fd90c928021abc383908b053a426c15090ad27621c8c29d90bd27b6095486f86fb00c2131c36b8d8b079e501c188849b0506214442b89211116225c45484e1272a1544811875107ca0be43b85407a1c2362c25c837d08760be4174838d08ba0fac9fc500d8f9e40343c654018dae1c7a9fdc6d727bf1c0c38f53d984b20a3a996c70511d714c436d872081134f9c864806103d242b49fd908b053a426ca0380892762436438090db0e521c0c86f86ff04aa131c1e7932d1142229c49088dd11d6225c42a86a305060c4418f8f5d281242f427084e30ac2173477593df02ba10bc1c1532d8e021c0c35786b30d621bfc26385070bf6502485e90db21be4e5481183cf21c21c8c39486ff04aa131c25c932d1136225c46e892112022154a0082831dd60c442b0837d059a1d02996cd8b27b2138431186950d2e15442b093190c924cb477554098a761c8aa03d3fb21160a7484d940727634ec421c5407a1b24f6c9fd908b0dfe095403084c7079e4ffc86f871f0d561ab435386db0db242f486e876d280e226c46e88ed10aa1a8c14187292811501e86f90dd0eda0f3c84586ff04aa131c86c84e109c615842ea8eeb1f6e501c35188eb12422144a00828328134ca486d5407a1b2362c39490db21c2012c3f184b908760e341d9840b08ba05ec056802aa80b0eeca01c1e31f6d500637f825510a20a0c188831f1eba02ac0ae8128a7ff0fcc9fc53fd8d521c7a9fdc70725764fe60ee90228523435c9f38290a7ef1cb43a853f5894611729e8c3f1051d243639687688523435c4868290a79b13349e6490da1924fc484593db0dfe095403093f504fe0c442638093260a205c40e88151242222c48f88eb115203ac86f870327a21adc3b586a30eb624329fac06127e7213c48f881527b6024a9f8c6d727df1c1c38f53ed8c2a4aa29f5c76f0f9e1e32148d0d727ce0a42987d30f112d4fa612a86fd07ae0a029f3c70527cb133c29a8512a7bf1dac3b690dd0db21e4a148d0d921ae4324263806127b6024c40e881b11162374454885505220f3c3ae908b03d242b41f883ef21be4e5481153d98c4a18a42e6853b27bd4f3602993d8921b1da486d475d84aa1bfc140429180c24f6c049881d1116243445484c70eba408c9ca90df05224f323aec81d1116243440b892111d6205448f875ca7c71c1c95d53cda79a422a3aec75d21be1bec075908b256f096495b475d898e1c0c3ae861521161ebc12a86ff0ed61a8c39493caa7c317342f793df89c642f2148c70704b20a423aec70704b20ffc148c291062243843ee90db0e521bdc3ae53db805a00d401893daa7bb129434787eaa7b73edc85e85ef099a1b6c9ecc53b09f14f3638193cca7af0c4c13f53d58fba) (q (ReplayFast.packedGroup 6 0x1c6438b90bd099a4e6c2f790dd0bca13d431586270f6e1ec437085510d0a198c2fd90ad21be438486c93b90c12422c324856d0eb63baa1fed02307fa422c39390c9273243821fec4f9008a408c86480891b1601cc1fe90ad2772215c04c90df114a1ec42fe890921c2437441988fd0be24ecc1dd816f086e1e4400583cf0ce6084c0dd815b287d0ff604490c90de20efc9d3884f07fa02221dfd0c9077e215c856540b8dc2502aa12c383244e0e12a10c6890c5148a624d9228a80b239c44353ed80e60964989870d067a0d0ca3048fd896a5082433c3970351215e27c93b921be01cc12c808921921bc42638507272a17ec81183ef051e0a2438688cb21b5213e27c80890d8e1b2486e939b21791d6e04486f1098e0b5c0a6942510a2215c42789211116247c47e88a910ce1d04284836b0eb64f529dcc0730a1d4e6604486f1053e4c3486d939927724f4e4458856a78b0a7c38d522f81121ec4a0690e121ba0a7c1dd909b097210ea1e8c4f9008a0224038817b276643743d890df07e64fb2140c72701121bc41518281204650141e842818e4e13e404486f100e205ec9e2828087fb0ad438d43bf81121ed486f87110f6e43743b785f121c213e403982590de2131c6c5850727a617ec1fe83f70c4a1f743f890db245e51241df8f5d08ba0cec14654678f6a437c388861528e1227e15183d085030954263884f113e0a0428383cf0bf60742a32c54d0afd5186147945f87c61172393c4f901121b0c3648726a8b707fc064542584aa5092a2ac15f024d395627c8d8b0aa2158472a8eeaa773022437893b8a7974f2c986c255062a4c32a02d30b0e354fe6024853d2721232e18884f9039e074410b8013013204c408f8f5d2892165c45193890229174e05981288a0b00fc263885110ae24844458897115214122e8c03f098e23c44778921123e225c44f850589c2138c28385050ba6174433f85470c6a232c300528b813200440944e5582c20bdc0e948f784b20ffc945476da74e1c6a27cc0891caa13e415c90ad0eda018447b90c88edb395404484f9057242b4152908b0eda231c9fc476da8aa3edc04490c90de2131c72a8525280a17ec28388a3122220b427c82a52116096415c90ad0eda426ca2f902307de01f495d928505121c3410b8311066a436c7ae8597011a0452a2ac1e31ca950160448e552192149427c82a52116096415c90ad0eda426ca2a83ef00fa0a3c144870d066a51cc86d8f5d1146165c488882d0eda426c0448e5509f20a94845807d04b20ae485683ef05120cd47ae8311039e085c09d8114a8070fc421c53d184b20fc4388828a8ee30964147828d07c60cb23abc6710ead143e12c93d089f3395404487710a5642f4266852521921464a0185ef00a613e435286e521ba143c3089466a807395404487710a5642f429290c90a32500c30984cd28dd500e72a94651f6d4dee387937a9183249c460536b80fe49ea92bc08124f517d62fa936a8ee339543b8945b28091dc6a2f90230ee239540448d8b28c2437c3d890e121ba500c0bd85f1077618940d4800b0f221a5c0259256a8c35014a2f902300fe1dc472a83f328c1516636f9458a8fb1314271547b84aa0a021e8c2550de60f42a3cc6c90e35501672a90c900c21dc404486f1098e51e42fd8507114e237442a876d2136515430a90df0f62437487084b928f6422c12a8281079e501421a42e98e620ba2a3cc77128be408ca3c90df1caa022438a87b121ba078c7db83bb02f617c431392af0a8551ee1f78438a8f351549e48771283e0fcc34784a50eda426c3f684b9087151de384890ca8eb04cc049547187fe51c29a4c07d04b20ffc9a45473866a0cdc7ae944921b551c604487b70f5e1dbc86e53eb8dbe4faa463c259118d4e9612a93a4a8df01fc288546d8bde189aa32c1d920451db672a876d280523de02f946d04b2422a465c8cb1232235a3b6c76d1caa23dca2dc61327f123dea3290ad0eda395404482b703ba408c03f817b03a20f3c1f783f32116437c12a86f300be0a0442b888b11ee516c31385f10f624372a2dc089056e516aa36c05f00ba422c81188c787de231aa35c6f327ad51a60578648a8c701ec93e545d8d92206e376871a8edb395486480610112149437884c7056e518c8459465215a1db42fd8507114e227c46e891f10aa20543ae83cf086e0774811861521be1ec486e83bb1f6e00c4a2e476d9caa500ca2f902328ca42b4a31908b2192395404487151b1605ec40d85430bde014c0d483bb21ba1db4a33c7b121bd1db61f9941f0872074424b80770ed9206e03080890a4a0adc31385ef103642f40a980350125206e12a80610112149437882b706a6206c40a88dd123e2154075875d04fe4f5c86f83cf062a3d74a0f84370872436c10e84730fba12faa31d0c91caa018404485250de2131c15b825928ca42b4a3185fb0a0e229c46e886d28be408c03e83ef08720a24253831102a60dba9e8c71127a1518ea3290ad1caa517ca319022a8cb07a472a546387de01f4a30c1d102f6500aa2fc1dd1ca951760a98092a8b7022429790bd0d921464377871aa8b31f3c3a6535ba6b62072a2bc81b06d62374436544f8e0a146494a538780fe4e1a2f1c5e30c911866267807f0c321452289c4cf0102144aa26c92111f9505610b81cc9053247c41449079222) (ReplayFast.packedGroup 6 0x162c9b653a3a8f21b2401f88f124da51f2866d0cb1eb6422484c86f3272a04b4477871b28f21b1485d940b21994e7686890d50f621f7486953998de24c8a9cac06506261bcc13f538d8e1614529c5d0d10f62434a9b8c6f126db4c8c9b4d3070b694d8e032831304fe4e2c08a53279b1a4eb43ae53198dae1c7298bc58b0626029c37f9248a627156c973530d8a42146c85f52df8dfe0c4c91ed23d1b194b762a8855b0aba42ec86692d98dc213da90fc6f1243d4b2e84c82b521954b26067802aa58b42b437f831324794afe0bd935d03a24af624e92bb8d12484a950c66708fa4ce2948c667041d4a1e0a1814f1d9d49562c585891ec54926088938b04fd48f645493d304fd48d691a909d0536423291ac2a3056a420a917c33724431c34146521fa646228c45e85b5243b1a443145209879e073a870cfb90a423ed286fc7130a2943763828514a1b71bf498b483380fa20ca86cc06f252924c6032938c924f07d49b8492183ea48821e8c6f307a1036639680d8923f0964948450580de141248cc05b28d5244602f93d6921f05749b448f9899a4e72476c06d2819239e263939491cb094c95e48dd8f7e4b7246dd2d925a5236633892488f9b1efc3e6426984a609a2131c25304c5099e1298266841307bc10444dd898a137226fc4c509bd139626284e491af103c90f421b83e2086a141c255050509f612a827c8a0f131c283427f84aa09fa46ac4a12469224e3df92548f931efc3e44503898e140a284c4c70a111f2e3df87ca8153224c054487f912621fa420c893108122164738884915f239c472488b91ce22ba41cc8e710712016445880490df222c437481d91162072401c8dd1005229e46e88a6905f2374417472b921e1caa456c90f115921ce48c88729107249c44147fb924e1fea455c9271155221e498888690eb24c443a48bd922222f2411c9211045003648f800c8e5723e439546a391da1a8a31ac8d70c69234e46c8634910f234c31a488591b618d2441c8d50c69111e4438446903f221422347fb9106111a054c81f015100363fd800c9007200c0064805900a0032864c7cf0dbe4e8a85ec6b70e9d42b637f806d0b164c8a84dc1f52861422e385937ea047019ca24475d80da1d721e6c4cf07993ede12c93629ebb095c9b64eeb84b24c4a132c6cf04c9395626993189b1b01b49934d8b89a24b2201ec2af0079362626692ca9213125496248fd899a4afa47bc07d2575232e0fa9208830b07e40c242cb84b60b2a146c25905190a2e12c828a8a9f13442a7420d83ea0832107c1f5041d08560fa821484ef095c13b427584ae09d2138c25704e109ce12b82728513096414444f5899a13d227dc4cd09f514562678514872b09741ca45cb89a6172a137c25704dd088e0fb8222845307dc114422183ee0882452c471243913de26684f689e71334279489780fa23da30cc70f0c31215e03e93e285d3096c174451180f2503a27cc49f25bd102626692a087fb19bc91e434180ce01b47a9421f88ae114c20140898a224324044806d211609640338f5d09f210240388d8b043e0ff485683ef0512047c1a0833b250e1174427c43708e610e21fec4090a224324044806d07fa422a419c259039e047c144421f8a224324044806d211613e4204807111ee019c7ae80990022049c094821f068a4b02288c4f9081201c426785370a2120b64148894904f058404c45118c261442403c11700551f4610b81148eb71a743af430f80e6096419a828c86130c24226830e88131d6c27c840900e6408c035872721911d6e27c840900e60224393c7130a6e4a5238bc533252910268118409211514160af809889c318d4223940511b5102627c8069011201d429b84f927b650f2181c30308b90f4614f930c851f14dc03a82818e164a52109c53700ea4a32075c537099e1844204408989f20224864821301d614749fc90bc81d70a0485682130112432437884c709f2362c42783d11f6e03ac84d93f9217a00fc28290df0f620a3c87090dd211612e421c843b07d60f941da845d0e2e04c40b0815f28723bac7ae90db03fe029c198873506fa036416690d9018e3954413880709c11c5e14090ad042603ac84d90e1097210ec21c83e507d61c5a282c3f3283e10e434793c909724b42075c84f01124324378850521be0a3c845829f01d6247c47793c489c71cb43a6428f84260a0485683d11f6e13e404487b121ba4e6c85e803f21c2213c03890c9098e362c12c885707de228421c843705120a3c49084af096a0eac35886b30d4a1abc386889708ba436c27184e1058e232c2e685510f1a153c3e8860e8a0b213c14090ad0112432437884f92772422c14f93ca8503084c0d6808921921bc427c8d8d1b121edc3da842d083a4374427939b217a0ff484582810eba14147db43fda8ce0222109d023042650f21dfd3b72645084e86484f90112362c02283fd21360efc28c851d217a13349cd85ef21ba13d431587b70cc642b487080a127b623f40b0801b042606921dfc3fd213613e4811808921921bc41df908b050242b491790df21c212e421c843b071a0fb438b813128724f5238bcd8b28490efe1fe909b09f2011481190c904b201cc1df88a301322444098816102be20b47758f5d014e0864086810f0622165c98990da87fb13e402290c90112362c1fe85190a3a)))) (q (q (ReplayFast.packedGroup 6 0x4b9a2c6d0ad11464e24450926d00ce162c90f901d022a043c188800325ce04342ac90b08b0f0a8c99343eda03e51bc10c889f02c20454854831128a6431a002c037040e0224a068b7500ca14dc8658d831b0e40841f685870b1a50c40028ee90086209c00d84e11f6a077c85593b3273913860eb9020800b08640a1806500090fb681082190112050c4168ee90086058441381df003642ac0eb8fb5276643443d890d321aa12e421c83ed04422a6a1dfd2e7040b50fc2d94037840e14640448071104e4a1c102858b00ce138401b908d077e3b8201bc20709aa019c044858b098e01c441392870a32095437f90ad1142228c454926d27124f4ca4c80370d925054087811500060c7c973947d1de215642e68eef0c4a4afc76b85d51dee036477944e1a78e019c2c584c700e2209c28c82550dfe42b445088a311524e249e994990a7a3b9c01b84e0840b08145bac53721110816a0684c509aa01c428c825500ca14dc8658ee92916029c01d941516ea2eb4a4a816f054608140e890ab008a0fcc9d9938aa81b14dca064fb3a7ae3bb4270c0a7021d080e6c693070b61080601f8143014e156ca2d41798d8620220bbc49f08b9043617d837e8207058480f902725ce0bec2a881d2806f49b40328255042e07340e7935d02de0f3c14181030ffe00dc773803f1dad00de86680371f65001605390cd16ea225444c817902ee20a4412810d000a0c7418c8201040613825bac4c500ca09545ba549b89720e12416c0a7105a4332a4cc071104e3bb4053810f042e07349ae816f1f7200dc402549580ca095410b810b039a073c0b783cf10062154141546d889a4ce2a1cc07126b90f961f281d0a82b131405390cd0076505444a48278086209aa19c70b24f95056414800d021e05bca0a52c580ca4b12a06c53d21754f1e29e9086a6174c2c9ca476d8eda4c8a9e2c7dd1ed14c9e20e9326a627154407952df894a48763479212a1c3137ca3e85510ab21b0c87182fb27ed40663318578975b095480c8bad098a42ea5d6c0a700ca522c80c90bb00762eb280cc065014e04e42c590ad264e228c1e79389039e3e8610b810e998b14dc1034bada19a2254096800d28f605bc1e781d096eb029c01d93c4840f2dd403980a1013e010c0b48cc5011243845ba8073040e3d3486f8f5b013e01247ac80431d9e01147a38fa11ebe4f1c92a8bac9f4301ac9db85fd1ece143ca4a4cc596ea01cc8708207198a028404f80490086011409890df011205a47d093c728622eb2662cb7500e6437c87082070112406404f802d0092010c0228cc524394b7698385b2a43f42bc77283bf215148760508131219642ec77490cd0ab6029c44c882528720322866c03b2625406603990df013e01240219448998b162c5d64c958da251f25bac72316e92eb666281b503663254a068bac96eb2dd41038f4d21c24064314943d175d40660d98cca97d717bca1d4b758112081c870940f17d62fec03180a1026205a45ba8043219a48d404f858b0432075c80c921f211940662c58063215a2284451926d2712043c08a8003062642747d793b521461b1c313946d0b9a51f484b4beb814204c4a0790e1040e02240b090190b16408486590891dd22dd415190ab03ae3ed402293db276a4b7486886c7243a16dc45d926d0c4e51b42e684dd21752dd65f5940d16e9406605081610262503c87082070112406403192df293242349ea8ee10de2029ca1954998112081c870940f014204c480c8bf902c24b7c03190ad1142228c93693892932526c0878003014e3bb40eb8ed727b64ed4313946d1de61734a3786c728f9526e87081b3198952660319499021e029c0ef8ee4a5bf018c7748219014e043c0eb88291f6a22e402292dd243a16c280cc0a102c204c4a0790e1040e022481090191db6019c85680a711464e2445e810f046e16d25fdd0210b164b7a5bacbfb03662dd2a4cd3d7203a0a8c9ea4beb97f606d45f55497862609faa4ac1db1ead524e7b387b11ec95246024809ea91f1124205548d80924f8e36d84f6a1c31c8c870530d8c7e1a62870d40f0112081c9f1930d28da075c870548b8de61bfc8655489844212742508288a90f11dc1085485892e088296fd2df203143369d390cca5bf0194810902520360a7c96f5483871e0612a40c6db154d51fe1c98184a46b48d48579085053e4252a39c671041d51c634f88e8a78b4f14989546f80c63b9c85f90bb014e1bc410c858b28674c8ca19810e9f433b6c810901f1f42029c01d855b0b16019c0648821104a203c44c93c8a8d71a6c47453b780761bc498993b70a0d519e3478222877f00ec98986f1077d5186039922ea8933b6c8129021203e1bc42c5806700760efc989543f917a22627d0cfa11db550f63448222a8733ba40ff8fb49f4307fc7d054318b1e162c86754218bee485aa07c075252d503624e8220a80b361432453e3a04a148481053d7843240929eac2192031407610c901ca797156c47453c991d21a6c991420780e24e4400981cd03a21274a109212840b162c2c3858d2196360c6c38ee921763ed484480a7098a4c4c12a8065112a22640068829104a05d40b98005021a081c1028319063a13829e2c00d11294b2e96590aa905b20b408753a7a196422414f9098a4b7496ca3c530ba61651e2986d30d2196149c85d536d8de2) (q (ReplayFast.packedGroup 6 0x1ec47b28f691de24fb492a8731046e2eda3cec103040a077c7a64205820600140398207112e3d9c2a08f5f040a1c349ec83ed87de1ed47ab42058206081c0448005198a3d6c2a08f5f0a7a3d6436488971ece01cc28c92550f6a3d5c1f792a90512073c7a384a1007e484c31b863f040a3d64044882707da15ec6684731a4aa4da4280450385de1cc477044dd8b6622ec45c926d101e4f221fbc06720460c5ca1a42f7871a0f0a08ac7110519044e16486c0821b045400381128207081c2a08089000a0bdc9dc84dd00ce162c03982070a3214f408683f70e1a3bac9ec831107de040c99185030de21e7487441038286019c2c588a1114649b49c485870222409480f800326e21b24081947c87ef02240a180670b160fdc85290f120460c5c45193890f66161c81643f78286019c2c586fb2646228c9c487b329121a7480d9029062e1bec1fb9322821b0bdc103853d000a4ee404484dd0b1601cc28c922f104e1f4487490c521e23bd436490230ab604323e8c14300ce162c27e86fb2646228c9c487b329121a74a2447b387de0a240e783110fa11a7610c85fd176d0bde103854105ed0fde45189070ec50bde00282f707ee42bc84e869d21d2225c416469d840e14f485f808902861374033858b0a321bec3d9932321ce43ac45188bd0d3a036487185590b651a7604484dd0b16019c10385190df64c8c4518907155e43921fbc2f7040e001403984dd0a7a02240a180670b1614643789323114622f476d83f70d3a0ad42d990b7215242e42ac87b1216242d406c8d829db7162c03386f12646228c9c481430e22225c1468311022a161c80e901b056a1a726c1c58b00ce1bc499188a3120e0fdc34e82b521662abe18b876287ef42543da90a485ef081c002807309ba14f4044814300ce162c2638519245e0bdc85790bf21ca408c45088a3115249b49c48edb085a2aba17bc14300ce162c27e80730de24c8c45088a324da4e247798711112e0a349ec831109360fdc08881150b0e02940018d832892358c973804302c20bdc9894ef380ce162c41386f126462284936921f0f6a43148668ef48d3b019c2c586f12646228c407890711de51e438d90c721521a743da8ef3218a1f748614f53a60e4c8a779c3170ebd3b6e28c81611f663bb4a4c803b0ab651c2485c5f709f520b60ef902489c31abc3a644dd800a01cc1038519011213740a2940d105a1b246628d851db64ee486987b10dde434486a84e1051a4f6418883ef2042242c9f68ef1876a12d421d490b811250c48678587105e242a270c4dd040e50344168cc5000a022428c86c91db64ee486987b121a205141a986b10d4a1c34a0e94311f6a00fc270820580e60fbc14481d1039e10e442784950042004c90992d7013218dc34481690422189407b85cd0aa20814a3e4edb8e2a0d4c96590ab0f6a434c86a87dd28623b6c8674ee98e6a3b8605682ca9db71bb418b876325461c6a2c3c0630b0d13761038089105a050c26e482d8a6e150486544dd840e503400280730a32022429b9099245e209ca188ee9219a156c1024005905a3d4c10380050a6e3d6c1a085371eb614647aa85411ebe14f47ac86ff053e51e4477880f025a51ec1e785070d920f447b184dd0f423d5c7b38439109e1f749404b75892e12fa416cb750112081c0a1882d1db615048464edb80ce162c28c86f126462284451926d271222f42da86910a7a421c36486250b9a51f4001803f021e3eb410b943927a920b610385411059360e10c901e97f71c04486482d840e14645ba8089215a22a49e988a327121bfc0a180670b162fec18992c5022a20b414f93d697f7081c28c8b75011242b445188bd2712228493680050286019c2c584fd213a14f484b8d8317f601c476d4d838a7a425c36485191b053b6e36490ad11524f4c45188bd2712228493686ff00ce162c416831f214216cc2da85590d22427c31290a70e5a3b6c2e68faf28fa4d740018fa0905b20b408a4edb807e23a4a3e85510baa51648514ed7a87e43326c3c313028a0194053855b022220a445c85b296eb081c5ba82070a8200141038519281a14dc86593a72132522c985482d842e4824141458d8dae20222c3c21902290fb62ad858d1d9d00160028f53040e146404485410a6e14f47af8f5b1eb2161c41380711e9a16340ef8f57105a49540eb8f47276a3d943d883ec905b1b240868d8c8b1b05842a8855903a60bec7b045879d9e4a1c866855b112a226440788bd1b1a495426e8f570b6e1a443128f69097210ec3fc87dd0f16524a26ec7b507db4f147b34005840e1504002410d914622f4450926d09ba16bc081c5cd006f1a443124005840e14640448037000a162c0338103211a4f54378853d02864c8c84388a1114620b493693891dc2043c0b0800325ce15442ac81d305f6423a081c0670112162c1038519215a2284451926d271214f408190bf27ae050c08a810f1f660c4418f800302c24394870810d0b9a438c31285590d22080a081c0890286081c29e8519011242b445493d3114622f49c488a124da019c2c584fd07da1b24866810302c2360c76d4103840e146404490ad114249b427e858b00ce228c9c488bd11524f4c29e83ed0d92161c2c681031b070864087800328fa173431286910b69040ea248103000604441889453205d040e0818bad8ab2) (ReplayFast.packedGroup 6 0x4fea816c713051940a613a827307624096172845ca043018c763901d8a46479a147c0631d8e0a3c8778297226a0ac48fa82ad1f6b361c8cf4f6390ae3bc60ee90789b0f215c417d0791043018c0ee8ec6851f018c763882f233e0a3c89a82a5053a2082417c0631d8e0acc15c8821a2da47d41798f64851f018c7638e05021a45b415b91f503a71b749f7410d85fa0bcc13993770d4a1a9c1d38771065a006414582cb07d21172031ce0503a645b4147919f00c6010c410882f0a8247d4155829f21de44d417e93ed02190bf61d882fc821b20bc29b91d90a32018c021882103a645b42a091f5053e44d4039809902b63e7403386f123ce162c99188a3271204c49b691fd062e08dc086482f80c6010c0e9916d013e02849c8805900ea01cc037813120f2476489a8f9d23ce1bfc189858b0b0e20bc9c4885511460a0c0da85089043018c41091d900ea010c778482180c6010c41086f10dfe47d489a854115f701cc04f482180c6010c0e9916d104247d42a0937d0262056c04f939123ce3e7403990790b1608649b191349043074c8b6901d15f601cc03791351f3a4e5409688ef10412bee0318043013e407403181d322da146429e91e7238617ac81288ef226a04b403692c504fe3e74188815b26a920868f385eb8a421c6a031d1e71e82018c2f58821013e146429b853d0a8247648e191f50de2081a410c0631e82074c8b68049008e470c877830905a640822f5c1d322da054402c807500e601bc8ec9135262e3e72031c1d300c6012429e8afa80c7074c8b68f4102a217ac83c91c3098a00ec2ad8f631f6a3e740538063104201d403991d9226a146c2c58d86904317ac83c8f4103a645b49ed809f2026011c0b890ef04a60b4c006882101953ed62f5907900de4f6c0eb90129ec7074c8b685190a6e15048ec91f500d60a7c26e8fb5226917ae7a0828f233e074c8b6807127f2470c7b185190a6e15048ec91e723ea1bc40a8855b219a226410388bd053e16cc89a85890b160fbc8fe85eb1f393d8e7a093f92386074c8b69391008e43bc1848f6305a6479c810c55b0afa2f2a147d429051d200683c81db20251cc640088e8851f47d48f387b724024e6c8e181d322da0ad4147852728f2081c4778f41204214dc8ec9025226a201c7ce806f02b602ac39850258a4e081c7a0804328f223bc40780731f6a4c8c0338f9d02b60262810c1d322da0ad43db92012736470c1478527040e3d04021947911e621ac81090ef0dce409489a8073013a09cc09882cd09520dc2812c1d322da0ad43db92012736470c1478527040e3d0402188071f3a01bc0ad809aa0430a3c0e9916d056a1edc900939b2386149ca3c88f1253a4074020842704cd0a3ea1491f50dda1bc48fe828f23b1407e01c82d31e3d407636486c723864e6c9004fb580e616242c591fd07da3e727d9c8c30c693e8637382749ecf03942be4f658dba09ca7b1c2ab05260a9c8fa913510ae467a17ec2fd04dd3d8602383089ebf1c1c36e8f57a7b20a3413a922904e53bce374827490cf06bc006421388ea12ec229830a83a73bcc0e9913528c247f403988671f3a084c8ec80672046165c45088a324da4e2445e8f571e82029c8f3813902220c4495a828d23ea1a9486685b323861544024853d09ed3d6e37482729eaf074c89a8073104d084e0e9821322693d360388098913f12e490141d39de6219c7ce889f20263d3429e85370a82470c8ec91e723ea00fc85688a124da4a7497390cd0aa23d040b08f5703a53d6613390ee9eaf0b3417990ef053223927a6cef3113e404c050816123ce3d0439191f503ae41e49c893f9008e470c2be90ef0ab60a645fb4f47808e09ba77ad29d25e13bce8f385191de61c8c8fa4ef38a32148429391d9238601d4a48489f808a227c8ec80751de314dc04f489f808a219c7ce8067113e04c40b091e71e82162c7798ef5226a5184778902323f93bd644f91e71de6219c7ce858b02c23d040988067008a3bc48564ef38a42146c8fa93b123853bc605388a1114649b49c4810f043241e49c893f90a82470c86691f4913f011476d9135113e0282775d19f03be41e276dc0730131227e29e91c30a8247d48f388671f3a019c37885190b164c8c450926d219a3d0445493d3008a51040389079113e467c76d829921de0bcc1db826e9db7019c378932311524f4c13f831128a6480a767d29d04cd360e03a944490cf057c03780991d9e44d46c18867008e43bc14c854123e93b3e0af806f066a4a2a6c1c15f0141219e0af806f10ce470c024853d0139219e0af85050142146429b854123b247d48f386f110cd33160378098955f1edc90048678086081c7a0482d808251f413385cd10cd201e379930a8fa31464297947923851ece37982a504fd160e43b83dc8afb15f431d85828f3b1bfc03683150b1248f2398c6ff00da04b4a08827e8bd70d1438692888bc705ec403935c87db0d149104207a4b64332102c6f111e223bc936880f25ce168c99141038bd6178a002c00500e6040c102927b1eb5081610281310206001403982070a32022404c80130092010c7ac8ecf02a23d549178f6324aa0fb42a08f5e87db1bdc8668895101e4c8c0358f4d112e07441f68f66840b02241038005020633147ad82051e9a34dc03985190a823d7c378879d1eae4ee47b385fd2912))) (q (ReplayFast.packedGroup 6 0x2ac015817b20f201742fb828f121e024c40a8291025a05bc19691f5266604a47ae8217062217ec3d981bb226a0f3ca214f5d80f6018c763812924fa0c443898f5e921f0134267825700f602ac015817d00c63b1c7028131266604a4250815322da243ca0d4801809a17dc7ae880122d93d760318ec700b647f419691f50dda0a3c18b813d012620649c9886b11ea0daca3c871b059a470c3638f5d07824802400c0631d8e016c2fb828f10022abe09d80929003018c763805b009a0cb48fa91fd102a04b45579135063e1eca2fbd1e7100217dc57b806302aa3b1a2fbc8010ba247648f391fd0b1e3e74055807b02520c4487280631d8e00c48098035238600cc87785d123b21ba48f391fd0b1e3e74055807b254e05f440081292666128419691f5005a1bb41478e050e361b1c90085f707821e4413b848305d61172872c0631d8e00d48e18001065a47d4477812d0f6644d4389852f252920068fe85d123b2018c7638035238600cc87791e70062404c872858f1f3a02ac03d92a703ba2002872c32d23ea00b40318ec7006643bc01a91c30062404c3b692010d8e04c42e891d923fa1bb4147871b11e622f42d98551218714bc204476d8dd217dc1e084fb01ca09da2e8c0631d8e01848fe832d23ea1bb41478e031c0e1db4027804b2386404c364871b03b217427afc7b322692abe19691f51c0a0bcc139810d0dce2abc8cf476d8eda479a6c4c5ef1b111db60318ec700c247f419691f50dda0a3c2c484330eda055499186c30d921b1c01888a32386480480988bd0bee16cc2a884fa8edb018c763806123fa0cb48fa86ed051e162421993050d861b2c0ab90ef22da161e179827288671bb42c4876c865b018c763832d22da054c0318ec70b0e4764219851f23864ec42c9d01300c6078c7634433a3fa161c8ec832d22da0a3c21991350f3a479a219c593238647f42c391d90dee018c7638433051e381403c8f5f21de00cc87291e69ebf01547af4d8780a650822c9d1fd0b0e476437b80631d8e0184196916d051e380c7038035260a024c2c885930b12205c40a926d253a04b440786a10a0e44d40e990ef0daa407ca3e88e90caa16ec2b388ad11a520a6169836a900305ec83c46a18df24e922c3c43300f64f9a219c32d22da47f40318ec71f3a0c5c09e86a1233e20040968829086644d442b90792502161a400c6a1233e20040318ec7065a45b409e805b051e20540499021218520060318ec7005a00cc01890ef20261d8e36e8761876e09d2350c0631d8e1a8401a80311b0d10ce37c8910873b0e7421946a1851e018c763805b065a45b409e8801102a47f418b9287120a1d843508762a50f47f4940c58f23cd20060318ec71002024a91ec1e120f13d8e03f929890033d8c8ec91e70a52470c9d8938710013d8e0318ec70a3e3d8a904c6d511d110ce3698266865b1c8c91e90ef23ce14640318ec7065a3d040178433051e47f40a58093102e49b492d92092385496e36a93caa47b018c763832d1e820a3c8fe93cd243e1bac38291d921d2479a90fc6dd0e3d482629891d921e31bdc874c02f029643962c493048e73152c39c50b7871a1012219c0631d8e017c02d91350a223e72196c32d08653d8e0f38d87a3864ec48094771862248f2219d19f06f7018c0f48ec6865b227c1968d8722690cb60318ec723ce4f3419682f321de00cc166828f23fa017c37c877100c63b1c02f8033102e205494e812d04c651ec1cb8432865b0cb47b18d8706f644d27b1c0631d8e00b4019827321dd0dee8fe86f900c63b1c02f828f21ca3e740ae837b062209fc42a93930ee30554049432da79a3d8c14791fd00c63b1c70286a50dba43bc019832d23b21dc489a90e51f3a05741c2477181021dc27b1c0631d8e3d8c85b90ef00660cb486150e58df2017c09f831f218b024c98d827e9ec700b40259013065a43548ec432d851e47f40318ec700c21bdc2c49305264604c409f88a906f63e749e983110a2209fc89a428fa3fa018c763828f065a47d49e690c51e8201347b150c5865a47d40318ec7218a45b414e82b3055244d48cf90ef10ae014483c81d92025431619691f5001e018c76390c5226a0a5c877805121c3078c8094433879e10ca86ac0631d8e07649c39078a18b018c7638511256a3e74188805b014e04cca2890c3a3b2018c76384ada70e3bc2196c00f00c63b1c15282b9056e0ac489a919f22da43bc02a8051009a470c8098f410a560cb48ec8061095a41e41f7828906220cd47ce80a702665142256c06303b23b1a196c0631d8e0ae48cf82a5226a231c0ec9078851f47f40318ec71c0a0a3c7a0832d095a43bc9e691f5054a0ae415b8525226a467c8b690c323b112b60318ec70a320ac414b91f5226a40848ec808125310cb60318ec7065a47d42568f63a1de0a5c15691351ec6467a256c0631d8e381436e827504e611ec862907921a644d4150829d233e45b417284aca1a701f47af44ada18a41e470283a708ba12b4867c3eb087143160318ec703c207648cf83b720250cb60318ec7011a00bc70282a505720adc1589135233e45b4877832d0036020403e807923b241e47ce81d9014e408c80988a1076e208c13781a3059a07f4063432da16e1dc4352827504e60e9c172832d08ba0fa414450c381021c4c3b890b785e20ec413750878dba) (q (ReplayFast.packedGroup 6 0x7a48cf427d80c63b1c13e83b721c109f641090790b2609f412b800300a205ec1de827504de1aac015933101560c2c44f843a84fb018c763800300ee3bc20bac59b101a234a018c003051e018c7638173226a0a5c01890ee82e701e41f64031851e018c76382a5105a47d2001c0631d8e043489a803100060a5c306805121dd000e0ba831900c63b1c7ce805b0006470c01a817301262054096810d226a09f4a4b947b22da0f3c18e91f50d920cb444f8434865b05d418c80631d8e3e7402d8003238600d40b98093102e4a740188397076e3d6218ec10d226a018c7638f9d00b60c6400191c3006a05cc0498815025a09f4a3d83cf02ea205c94e803106f643bc21b86d5072e099a13ec1750632018c7638f9d00b6000c8e1803502e6024c40b929d0062043489a869b0de647d41bd90ef04ce0e5c21b80631d8e000c8e1803506323e7402d81730126043489a86f323ea1bac40a812d079e09f4188832d0e3d05d618c80631d8e3e7402d8003238600d40b98093102a04b40869135063a0f3c203947b0eba05d218ec3431dd60c74909868f06390d0e14787e324050c76018817b0632018c7638f9d00b6000c8e1803502e6024c40a880f021a44d40e581cf00fe17ec8ec86ff0a0d0c6600191c300c63b1c28f91d90a5612b48fa40038062043489a80631d8e3e7402d8e031c0e014c1a1860d276247d400190ef0066080c7da85d10125080e36580330de6016c40b8815253a04b4472826712321ecca3d838908ce0c6418e888110b20b82001c10d226a00c4029860d276247d437985ef00c63b1c7ce805b0dd247f45f5943b0aa2476428c91e7215a162c09f88a3260a080c9c48003046e043a306c031021a44d40318ec7052e0a8415290ef233e1d8c8fa4343868647d401880530c1a508490086c7021a44d437980631d8e0a947ce8133014e016c14785ef287613d435286a70dd21544877901310a24ca413f501380c63b1c0178823253a032413381fd1ebf0e5c005460d821a44d40318ec7068647d41528f9d0a324a0440a880f0a5e4a8a2cac6b1288d0d0e9d8803180c63b1c8098031068505d637991d9270e47d2018c031202505ce7da8f9c8063018c7638f9d0276018c76381d90061041e3748f5e80633e7481091f500c63b1c018805b021a44d4152860d0126205409687b304aa1034379947b063a041c8ec828f0e1641e403f9028820f00c402d8093102a203c40b84c7260a141c2ca81070ffe05c40ba817307ba499c300502180c63b1c86a91d9021a44d494490ef052e00c47ce805b20424ab4049813f23cd4ab69e68815101e043489a8f9d28264a8e8ec90ad23cd4a26416828e9f6b018c09d8ec69e83215428c939301250dee0288762821b04348fa837b1f6920be3469212905b1b744044513851e1e0c40486d924010fd637480551ead04360318ec7051e1c340869013105e23dc1a1c1e7233d043628980631d8e04348b682b71f3a04f4147870d00b63814417807d02f60a349ec8343067a0fbc1fa845d233e0ef487780330d963d04049881724da4a74416839d04ce470c900839725590ef602883bd04de12043cb4513851e1c3403185131d8d3d060318ec7056e012c0298f41238648f4295884b27264a02943c04f09e92fae2978beaa47b1b2c80f51fd8dd2015427d4d8b815e362a814c61324f92abe435836a90031bc429280330d96243a086c8010219206e39a82ca90030a3c19b870d285a0a3c19b870d051a003c14580631d8e381440091f505720ac48cf90ef07d20f8c814480190120a3a086c28f066e1c3408691f510120cb6a16828e821b0a3c3868f9d00c63b1c196810d0a271464292851323b104360318ec700b64a047a0810d21de00cc557410d851e0cdc38680631d8e3814026828d021a01f491e919e865b0a3c19b870d1c0a0cb4877828d0516003c3b4849f0d4e1cd4139827505e24c82196c28f066e018c763870d0d9600cc40b929d04ce0e5c196919f073a480401e9013051e1da42f887d18d6e1a9c3c9432d902e4a740318ec700662394166828f066e1c34702828b07d20f8c3b4837d0e6a12cc22e428fa3fa0a3c19691f510021f4487792870d96206a943c82120f220040dd8f4123fa0cb48fa86ed051e018c76388f527264a047ce8077250e018c763828f03763d0440088f527264a2277ac6cb0dda3bd480f5289805e4392940c02f00b651d2874c17b076e06a23e8d281272623d440081bb1e8247f419691f50dda0a3c0318ec728f21c6c8e186c30d8e479c02a920121d217b48ec87d128754a064109079100206ec7a091fd065a47d4376828f00c63b1c9408059250f017c030913523b2479c10391c321bf184c29790dea50320040318ec703763d04017828f21cb051c0494f5f80aa50ea7aec02f0dda052c487d3bb0125200619691f50c1b018c2e88ec68bef1834303864883770cb48fa80631d8e06ec2e8c52d23cd06ee19691f5037643bc36591fd0dda0a3c2e893bb0bed17462e891d900c63b1c02e805f20f244d4309936a8bef17dc14780631d8e024c3b6c0631d8e0a460aa91e68377164c02682570bee17448ec84cf23fa0cb48fa86ed051e018c76388011f3a02ac03d802b02f641e402e890f01264e4c47a81bb28f21c6c8e186c70eda48020ddc0631d8e01342e891d9099e095c4008f9d00f6) (ReplayFast.packedGroup 6 0xadc5e854ff862a0a745e249078c2210123afc1fb03ee0c5437c805f04fe214c483875f025e34542c78d26a9fb0184a7dc09326b651e2a7cc317025e3452a6ed4f929ba34aaa7cc2d305ae3642a7bd4f7062e0c4c6d354f78c8e190431e86451a720c546a454f583f607dc09754f3825e34eaa6fc44f08b60c2c323863d29be36ec68f94f30afe35f416d89ed0aba36daa79c44f08b60c2ca7754f19b3a0c4c69f54ef83f207eca7853578a324d5aa6fd4df0c8e07e431e81fb29de0b5416b8d1b04ae4a9c015858129da292a862c1fb03ee04bc92c831102624312a78c27304ae1aac01554ef889e116c18594ea93db07e40fd89ed13de00aaa76d4ed0aba156469154ed9a4e15846e954eb83f207d40fd81f7134b268401589a5045625ca4d0c1f503ee2684115896ea9d3539429f94e7a9ce0a4c1548cfea9cf35ec14e8cfca9cb5394155829f1af553966c782931b45537e0fc81fb1a56537c01582571b220b4c227845b061627e2a6fc44f08b60c2ca6f8da51a5607ec0fb84cd099e375c6ef803b0dfe01b4a738d9105a61b541498f1f29ca2112a73c6ab04e55396096949729c709fc9e78d46a9bf191c0fc863d03f6096401584cd0d561604a6f8d2b29c609cc6c854e3899a375c16989ef29c3156c6f354dfa9be0b544fe54df8d56537c16b89fca9bf09cc68d54dd85aa346aa6dc13124b153660fd81f9254e348c023805119ea345c29593a30baa34bc37381e729ae3482971c66b08fe4b8aa6bc3b904e153563998648a9a719b40598648a9a3497402594b0a99f06fc0e2802aa6170f0498554cd899a13442bc54cb8c9e159aa64c49d0d1a071c96d54c78d621a943c954c5901a2332a61c49d038608826c3c6e51b0e50eca60c0e9042952fea5f8a8104622a5aa5fc24704762c1aa5ec979048e251aa5dd1b31d5e147c8e354a18cae1e14a5087cca9731cbc2a74f27890a1f5a64ac65b192a51122e8c5d11e4d50d63399434a96319cca5854b79cb2438c152908ea6171b9c13b434f8d161faa1a5c34f08a60d2a46ec64f2616237210fc21f069152d6071925ca967199434387f10d3152c62428210a95f038c1074cc98f021e0c664548b8cca522aa56c85f06410a2e388828aa957194444954a988f212643f984bea94f11e43ec54a580f20a22a51c0c505c152862dd9413a82624a2a4fc4990fe612f2a4ec68b25a152662338261084a0e92a4ac49506ee12eaa49c6e304e5522e3fb87d8a9131dd42e5528587de01f494254718eee0c9a2e8cbaf28e21742452c917114951c65d7947128eb199c86bc7f521ad51c611b8ccca8df02e4171545ba092444ca2cc07d0511514e3718270a4a349441d0524da88a4934104533d88ee4cf2a24c83f0411511e0719264a88b1cfc32d87cca86b12143ec54318cb62372a10c4ab08820e8a2b3c5470acd50763bf87b8a8371a1434c53f78dbe4fdaa0ac6870fdd504e46185daa8231e049da540d81ba034401553d78c7e15fa9eac57b27a71b84a1d53c98f42235a9e3d2370f914f161c4878526e13e7632b87b91f3a1f229ddc6430afd4ed61c4937188d64dc29d9c70d05154ebe3338210a74b12049d253a78b860612462c29721fd210642088c4a74b199c5fe539d8d06042c10d538b8dc609d29b8c3a310e624a43e45363893211d43f984bf24ba19cc17d87d8a1c311d41b990e0a6ab038492e43db84f60f6a994c5470b352216354888498f71dfc3c08c7aa64f11d48f3531780de04ba989c86310f54c2e49688af0d254bc60b4816d060a01bc77852d781ca0c2a965c65711254afe1dd8790a55b4dcc16f52a388f243ba810c4a120414a26387937ea42b11d41bc91e6a40749441d15201a422224a8fac3cb08ae0c1a8f3c4990fea12fa8ecc6570efe1f228e1c77f1149467e9d78709288d067e0cf8210a2db1cfc5b651359186175a877c37721c3125425f50d5892a0d322f0c5e10c9141e6333948687bb06d41ee5029832a0822810c11f2575407608f834ca0271c1c1454fb5886e028a7cec80b12513d665bd8719175d3bc6023809e9dd72d7c1158bb29117222c4964ec79252202c3de4e07965608ac5bd4e038a9e192264ac92b115a159a5fec0e12671246618288d3858a1d3244fc05325b1221635b874c90b3124c217920c904317c43c8481f80a209ba3b6c6dd04e11d8e33392628c1b08ac59d45d184562d622c9c6672671161603f92968aaf1b5480f451380ee4852223c6ff04fd0ef680f814926210c9e0be8394851f09dc076800a84fb1b2c0198817102a4a7409688e504ce1ecc23382bd006105e60198149262248f2031c68d25b500c6379805f0f6651ec1c4848d064e218c40f4003877a018c763828f000605cc89a805f006209f487780330eda024c9c988f5102e4a74936817906860fb48fa853123861b54a3e851304cd0fb637982918d961c6a0bcc0631d8e0a448ec817907da0a3c0018173226a1bfc1de80631d8e09f4877803300be00c47018e07260a024c40b881524da4a74096880f1e3e099c3ae827f0a0e119c1c4848d057a19fc223880123ea14ec8f391c30b0a23a4a3e85570b7622120bcc27d21de1b2c8fa8179051d12b634387ea87db0ef40188bfc877b000c14780631d8e14641a1901d23b10d0e03d8280865b05b4556431d8dba4bf218cc5d5192909f60318ec704fa))))) (q (q (q (ReplayFast.packedGroup 6 0x15415b808904a648f4422884910d60dac18894f502ce350c02d8c3293d7191c31e857f02920b5c042844f08b60c2c47d490380be1bcc86248ff8a3214b41a18ddc91f705b455d431785ae0024a6f802d089e116c185864703ea18f422c831704be094c36782a9203e211447f857f11f6131c03083bd0a3e148c6e98deb00a60f2c6ad839f165e305c05e8189001923ee323863d0afe23fc15486cf203e2124412884504a61c040a482d7010a00b4227845b061627ac28c88fb1866059c1a18902986700b40fa8abb14f625042ae94ed017a014c00681891ab523ee003805b0196157447d49eb85521b3c80f884b27262124412814905ae0ef4940800701961574a768d431bb614c41a149038c7a113c3ed82a90d9e407c425929f05ae00b422d830b1bc6191c31e93010b0237442b084e512031dfc61948ff85521b3c80f8849104a052416b802d11fe032c00383bd0a32486a47fc2a90d9e00b42ae94ed11fe146429883bd00c2376a47fc5510bda23f247dcd430686376a437c1f5031e2cc23b5c8e9261e024a18bc31705ae0214227845b06161daca738bd08ed720b4004475f8baa30b2394c1fb03ee0db61a2812e862f0024380814905ae487c0b98085089e116c18586470c7a15fc0b380890aba2aea004d4df002a005c227845b0616191c32084550c7a11643229205062e0d2400488ff05520adc159875f06da364c6fb87291b9d1d7e22c86451a3634a469087298dba1c1c28794d886db18f432394df0c821914902845b08aa0c5c1a4800911fe0aa415b82b30ebe16040168015002e113c18582d702921ca43b594ed05ae2aec1b68d81210e37421b6c2d703ee2e040fa8b3127e6240c437836c8ed707d46c78dd500a21584a7f8d5c8e531ca46ea86cd27e6158428f8901253e23a2394c6f7098e0b5c3948707289a35fc6e286dd0d9a4fcc2b086c111f627ac3b587fca89b1c1c22c864510ae143ca2686dd29b31b04a6b8778a89b190427e86450c3636046b18d950ac217f4617475f80aa1d7a47fc00908b6115418b83490c7a19043238645240a537c00a801708b2513447f84d529b60aac1538d0b1a061c1c36d850f0d821de429d921891ff513467a82d7089e116c18594df08aa0c5c1a688ff0c8e07d431e81fb03ee160468293f30ac2240c5988b8110de049c1b6c311026208bc1b6544d889e116c18594df0c8e18f402480470b025374a768c30983317541cf8c1891ff191c0fa863d1a5a343c16b8049008a16046ec8d610ac253fa004c45b08aa0c5c1a6831129be113c18581fb03ee0024a6c802d11fe513467a8049008e348ca6e8d1b0d9a0dac78f9505a53a21a2a26c2d706d621a4a26929d27e60994a6dd4db00aa012467e54db9a0a011c6c048ff8c8e18f46968d0f05ae0124a83400988b6115418b83490622537c016800929ba23fc3678f1f109221ac1b5845b08aa536c1a6400988b6115418b8349069a537c227830b0c8e07e431e81fb03ee4a9c2c0800929b304c4093400980a207ec0fc92a7062200b40fb800929b25414a8482d706d621a4a2693f31aae07640f38d6b1b8a542e1f79384aa13348c28f9508aa0b07ec0fc92a70126205c40c926d10d60dac16b94f99a461b34a7688e8a9b334b46ec82d72a0900260fd81f9254e536402e806103f607e495381f729f200240e681cb2a160fbca86cd5903ce371aa85c05d0c2600263948d191ad60b5c2b08008a9f301740308d611bc235d40f388c71b9d536603085192a1253e4a6c8de0aa131464a6c8d24a9f30b5c1b58869289a4fcc6e894d98e260f3247fd4dd1a36364c0a4836b10d251349f98d810ebf014c6a7874183f207dc0f381d91afe358c1f781ca862f1d7c3a088ff181e113c22d830b29be5364a6e8316a51f014c6a7431783f607dc5e28317025e34da607ccfd29ce0adc14687071b1d23fe3a0875f11fe539c15482ab051a1c1c68548ff981e1d04227845b0616537c3af94d929ba07ec0fb8265109221aca8188ff025e33da47fcc0f089e116c18594df0ebe5364a6e8265109223fc435950327e61d040fd81f7251e04bc69f528f82925374a6f805303f607dc097844f08b60c2c0fa8d3302c607fc53d4c0f8e82113c22d830b29be1d7ca6c94dd1a3633d4154844f08b60c2c0fd81f729f22f123a0c44f08b60c2ca6f875f29b253746078d1b0e820aac1498d29256a34723a0c6cf00921ca401687411e3d303e31e864729be01242c0844f08b60c2c3af94d90e525374607928f0d9e09943a0c84911fe53b43a05503862e04dc1b5528f809254146c04c0f8092540c6c08561181e0c549478d7aaa07012415582932a0615846ea92b51b39540e14986cf008a1ca401681f516621d044818333251e09a40c78d50a9b35374323863d1a5a364ca818d0f009216046ec856117960aac14994d8aa0734b432381f50c7a0aa458a95031ac2014ca83c5811bb254162b08bcaaa0707fc6965501825e35223afd4df089e116c185864703f207d431e81fb254e01442c0875f1bb234b46b0856105ae53fe0ff8b30a9b3369c95a8df68ebf18f432381fb03f24a9c2c094df008e113c22d830b0e5253fc67a875f1a3a0a3437587071a520adca6c475f853a1d7aa7fc1fb03ee0b5ca7f8561181e4a3c09794f6a51f190422a928f051953fe16b8d0529fe367414687071baa) (ReplayFast.packedGroup 6 0x1540298d7d007a354a1cec1f903ee018402f805d1b6a36646b3861303aa0ffc1f78dc10f6a36ba16cc031005a0a046dc8d1f001207dc36186e10dc61b7c6d98d7d1b7e0b645758d0100ae14ac59885cd28fa227440e8333073a36bc0a3809300be01744534b319b7234042958d7d03ea2cc44258bad9ebe099a598d29f24b636da575cdbf1afa36cc227863d08b219140228d530bf20f2c2ea839f17c50b666be8dbf055e0ac414c8daf1a0236649dc8bac859f0ae41588daf0ec235f2018c2811b7233c468f800908b607e40f6844f03f636dc575802b04ae096435686bb060a35f46cc80390d961bcc14c8b31182e1c6c47888ef11ea4a7409693931e3e099c16c82cf18324f4c2f2852f1a0236d48789281006130662f785ed1aa60e7c6df4c178d5a14642968521287634046da85ed01d636fc5d6c7b11b812cc6323863d10dd2bae6db82811b72347c32381f50c7a07dc2668db30af6156c4bf89b1219a226445e855b0a4e053c11885b68503347c32381f90c7a07ec1408aeb005613342678db31b6a36dc2bd855b0a3628cc2a08d01029605b44a74aeb889e116c12b83050d760a0400486d71a3e191c31e886f04ae35f422781f508b24ec429d8d53287617b46df83cb073e07fc4bb490383f207ec9ff4721863e3662140c2811b66347c004845b08aa36dc1e9855b0e4214d46da94010e021c1c47d8dbd1b320d2469d8589063e315a390d4291a020a046d980091b6e14a468f855b02960f4c36b8aeb02ce1c8447dc45b08aa07ec0fb87010e0e0d2409748a79ace4a146cc486f8af61d42284c5410e390a0600486d700aa01240298d7d1a020a0429d871d1aa6340422d845503f607dc37587010e0e1c146de8d99069236d402f81d91ace21bc2fd9385079e1d7442a88a70a12165ca79486f83f207dc0e64281852e23ec6cc4009a9be00241408db300aa01246be8d0110de0ac414b8db91b32240636d88fb8a764d42437d4df001236ec68f82811b6601546be82db0092340401682651092212c412939310de36e46db855d029614b40658007012521be02a80530a76347c6dd8d7d05b6354c227845b0616191c31e84590afe36dc47e855d0bda36fc1e5839f182d1d7e0ec8d668503002468f8dbb29be0a0416d8d7d00a2354c02381e31a010a0631e864709aa16040048d1f1b761584a6f844f08b60c2c140804700a234046a9875f03ce36ba3afc75f1aa60ee44378c168ebf354c26a863d0c8a36fc2fc875e850318f432384d50b02002468f8dbb0ac2537c016844f08b60c2c6be82811a02015c48188fb03420eec61687db120236fa481cd011afa15846d782ad179523ee2b081f717021b340fa800b0b9a139444e833304ca024414b8c271b324a146b381b30c3e30ba140c1f5166201140ff8d528013537c227845b0616191c31e80091a5623ec2c08dd71206343402394dd05022eb404b8de7157705442ad8aba975b377c6f3855b0a36309a487c1f70ba10a06004844f08b60c2ca6f88fb1bae240c686804729ba18f432385811a56243c4f58d47026e0a0404b94e1157527ae0fd81f70686025c093490f8012537c4818d0d008e364447d8dd71a5637fc4f5890f175a37d42938de6975b0024a6f89031a1a011c6c88d2b13d637fca27890e93d7116c22a8293055636946fa8707051a14e486c834c921f07dc77a8df50a721742481c00929be23ec6eb8d2b005a243c6c8805113d637d415b852b175a240c60c8dfe920753d41a289031b49306637682071bcd2eb600494df11f6375c0168d2b121e364402889eb1bea14ac15b8d472502205c93690cd1bcd27ae6eb890f1b222eb44f585190a3e4a646ef4bad8dba0a7490249eb9bae243c6c886dd1abe27ac40a812d175a421c6ef8c19240b4fbc6d24c1983f607dc37f891129c52eb6030805d1bbe4e1c6b949eb829207640498d7300c24e1c6ef490f82920aa42ab884b272627ac6fa890f1bbe018428f809293d70aa42ab884b27260524295928101263bd46a3805f1bfe53d41a28da4921f0aa42ab884b253e513c92d8de691f701240298d0d06e3078c6af4317814e04dc0654009889e116c18594df00120c5c1b882d70c8e18f4487857f1a1215740a888fa921f0dc416b81f50092011448794db1aae07fc58a8293054e0aac0eb8d9d1b8a375442b8d6a921f18f432380490b020b5c4f548e583ea53fa1b8c02d19ea012402380451a46537468d83711a521c0447285412431239668b8d1b1a46113c31e84590c8a34bc1e585f918310dc615588e510964a7c5d68d26862f0024a6f8317121e34949028d2906e20adc385802d03f207ec9538d230a561b146938bad24da23c438d86ef24fa1844698520580120c5c4878d250e164f921b8c3171a4e055c04294df005a113c22d830b03ea537468d86cf05524814424886b06e20dac18894f502ce090453d490f862e0024a6f802d2436345409e890f1a521c0490f93f30a3e4c0469153f3805a04f40308093102e49b494e93f31a361b3c90253f3805a07e40fd92a729f1487e69482a9243e346a90dc02d1a4e148c80f5205a9ba3c7c68d501f80c207ec0fb812f068a3474619c29d0dfe4312487c0610d8a0adc29286f1121d2cbe6ea8d9d056e240a4f5c56118610c5e18b814905ae0214a6f844f08b60c2c323863d0afe27ac2ae94ed1bca)) (q (ReplayFast.packedGroup 6 0x2ec0c8818909be2254522800c877b191c0fc81f50c7a07ec0fb8d291a1637946ee802f1832148c263806117ee0ef41698d8f04ae4a9c2bd85431baa2d5c5188a33017600ac0288d5d0316205c049829d056607646d18c171b95062e93687ff0316137a1decd291a1637946ee8c1917ee148c32381f903ea18f40fd83bd1b1e095c953857b0a862d5c6138a33005601441358d5d031e31e21decbf700c2148c01781fb03ee0aa48788093077a37dc40b869b10460c5c6a290c5025e0d146d14bf780c2148c01781f903f607dc2ad8dd5254e363c15482d301260ef440c869b10d64c142c593e11a892156129885527ce342c5fb81fb03f2133c12c802b00a6357486f891097ef00c4129885527ce34a46858de51baa07ec0fc84cf04b200ac01685571b1e01446ae927b0c2624460ec8d708aaf14a44888556905320a46c04855a7ce2152488d26124b523fe6d08d9d1af6156c1698c2690ab13f4129803108b607e422781fb1a52342c6f28da3005e052414e805f10aa37dc4888dd5254e0c146c782d31542059c47f83bd0d364312488c05f053a0524017855b0a52024c40b881524da04b4474869b122209fc5fb8d4490ab017c14e8149005e07e40fd83150d42214c42a886b27260dac04982d30a52363c9538dd499e3143c3f74c2d8566372a60bd50b1ae12cbe38187ee95d70d24a7a4a91805e00d4691493f86ae2b02487c6f72609229e15482b31afd219e448827e8f0f00cc0178d1a8ef31b5c55345578552155a394c05126150db6683851d1a09094e00487290e5a0db428c803108b607e422784590c8a07ec3c984cd0dc24a9c182825319ea33f468482d300720aac91e852102a2212468388250e160d0c9c68cf702ce184418b893f0aa21b0427987550f0e1de2129c44f08b607ec0fc836d0f264a9c18287290a3200c40fb82b70a5a149460c8d27272e02246ed825305a648f41a1938d108a059c6a1861312822a44053805b10ce35ba394c36d03f207ec39492a70f271e4c295852d1ba51e4e68485271a091ca61b6803103f607dc3948cf51a1e33f468482d3055648f40a8884910d6540c1b58cf7062205b4092472983f207ec15b852b0a5a149460c8dd31a4e37a40448ddb099a0b4c91e884910d60dac18a8da104b2437c0158d6f00a607646ad436d8062229c15b8c1906da305c6788d1b0d9600cc616939311ea1c6c37586ef15d61e4a1b6c031114e243c1b686470c7a07ec0fc890f254e15ec00486e3114e00c460c82b7165e1cb43a882cd0e522064435803115620dac0b38bf7862253d2597c031114e243c0fd81f904ae133c0158051254e36fc6ab81d905b235aa487c031114e30645fb8b2f1a9600c44538c1917ee2cbc15b80891b86364c37682071b0214bc4874dc3806202244538c1917ee2cbc15b8729102e49b48668d810a5e2bb41a1816697ef00bc15b81fb03ee1bc4030930502f20224878858b1b2634dc862812f068a35ea597c2b70c8e190431e8645280a05e477a805f00b637846cf81731a810db60178c19056e1c5432381f90c7a07ec0fb92a70af6150c5fb8dd11ba61bc498290f10b16376469f836d165d2fde0178bf71bb61bc4a7e4bf78ab62fda6dfc4cf056e370c478926d1b7e43340ec82d91add370ea2e94790dd61bbc5758e0c9b7f07e40fd8257254e00ac0288d5b219a355a394c02f2502024c02f805d05b235943948d349a970adc169923d02f2212402d805d10d60dac18882d929ea34d2616c09300ba30b2678c2b7182e133c0fc81fb04ae00ac0288d1703b230b616c8d18982f07e40fd8d25182e1bc403092a71a4600d4a7d4c1982ae05246934c179a363494400c06110012eb60b69258914f00c44538d0519ea191c31e8d090af6156c0a8816d15e50f4603683d087ef029c09b859707ed2cc6033943695d7184493e48c7855648f2453ccf50062002422d81f9089e07ec953830519fa0b4c1558ef51a1e1cb437084cd03f207ec3a88c2913f21ed6275802a8f270adc6988d9502f23bd402f805b1c1a36a43948d4a8ebf0184283439d83f207d402881a485031cb498e403d853235f2018c2811b72347c0fb8031007a0e746da86f10ebe340402480471b6635f428e82af053236bc6cc8db727724334a858dc1112a359c407806b0bfa141a3afc2b105720a946be8daf1b3201446a981f72a161d7a1cec03d00620a046dc87931a020ac41ce8d7d00a2354a3c9c03d00620a046dc80470a6e35f414c928d1b310e7615c82a51b5e3664463875e807b0a046dc8031007a0e74680852d1b6d0ffe3578750873b01240228db31aa614746da92fb05b307e40fb8613039900f61408db900621e4c0168d1f0c8e07d431e803d0092011c0228db31afa354c6db857b219a156c44e833304ce063c590403d850236e4018879305b200b468f80091a020e74872803d07fe36ba3c9c6c90d9636cc02a8d7c87ff205c94e926d005a0ffc6e087b5114e36cc57580511aa60c646df876f07721e4a575c02d03ea35f45d68056914f00b402a80531afa354c1338397073e4d3c6df47b5a53a49b401685cd28fa36cc02a8d7d1832099a1ffc81724da00b43d88dbf1b860ffc2e685ed28fa36ca1ffc7cf08b6113c864879104d60c1201ec817253a49b4016803d1b661b24a3e85cd07fe1ed46e043ff8f6e36fc9f58dc2807b) (q (ReplayFast.packedGroup 6 0xc40fc81f50c7a19140fd80cd053e0a4c14d8de50112372412b92a7008e0dec260802b1ba6356c6f585f90baa07fc4c440cd800e07e40fa81fb03ee033412b80470056098e4b6822b133d033669380070062116c0fc844f03ea07ec0fb830501120b4c06689a484a707e40fd89c7139200aa066c1f5008a356c05dc1ff1629001e018845b08aa07ec0fb8855000e34246ed8c19017637a406683491b4204bc18a81671a86165c56340cd8062094c42a83bd0e0e02ec22d8455051a2eb41a640bb801200c412988550b1a0ef2006c29d0dfe4c12003c3170d3e0034018825310aa0ef400484df0b3e001c066855b1a4a02ec0c440cd9ba201842c4858b1bb234fc39687010ed20d146198d9c800f003418b869f09be167c0188c190aa2094c42a83bd0012191c22d81f9089e190422a863d0c8a07ec0fb84cd254e0c14a2581890e8250146f082a905a603342c7886910da3504411929d272604bc13180930692001c12c80c70056063c0298d588e83191c320863d0c8a07ec0fb80610b12162c6c98d4905520b4c09780930622515a0c4c1891a491a7e0fc81fb0f0e4a9c54844df80620c5c60c80090062094c42a83bd0dae28c457b4317801a1544018825310aa0ef4004845b03f2113c0fd8cf51a0e156c68292a7060a33f4a2582d31a1e01762c48c36801b0024018825310aa0ef40fc81fb001a33d402e8cfd254e34142c68d070a3600ec0a881fb03ee343c2c486f707ee291467b88bb117204bc936890506221d6c474405d8062003467a88551a0e094c1de800908b6113c320864504be0b4c182805d054e539c68188570a1e33ec30d8d110bfa163461a85891a1d0176006844f08b6097c1828cf500620b4c42a8d0700ba343c2c48bcc80bb113c22d825f060a00c4004825310aa0ef436b870128964bf41e9400d801200c41298855077a1b5c32381f90c8218f432281fb1832003428c85230a5234946e893b1254e3564a0282a905a601740668aa71bc103360fd81f72a060dac9e78d4080bb00bc4348823253a03340c78262801b00c460c800904a621541de86d7001a349402e829d27de34720c4c5891a590176030803103f207ec02e8d1b254e2a446918093102e206493688bd11d2291434d8d2d260a02ee2c5901f1a29017603080090dae116c227825f00660c140498817102a2064936880f117a48246918a451a5a512c34f8d1d215a1bfc8628d14801b0034018805d0552113c22d825f060a07e40fd89c7179627245e487b507a50176006803104a621541de80090c8e116c0fc844f0c8218f432281fb00ba0c14a0280bb29ce229c12c88570a1e358c30d8d950bfa27cc617874100564a3c1e940bb80c200bc60c86d721e2024c6c988152896203c1e9869f0175017600680310012094c42a83bd0dae191c0fc863d03f64a9c2bd805d03f607e412b81f503122f2c59089d3005601441358d59031e2f820c4c29d27de367a02ec1fb03f24a9c006802f006230641298855077a018402e88a1114622a49368823117a207418b80cd01260a741598b570b120cb426f85cd03220e740c4432d9bb20cb469f4189831235440b98d3296af090c2d8405d8c8e18f40fd81f9254e15ec00680311832094c42a83bd0012017415986470c7a15ec004803104a621541de86d7155a28c60b388fb0e3d0cb60b98d9c80bb01840fd81f9254e00bc02e832d27e228c46c6932328d63672518c5890b161634323845b0c82115431e864503f607dc1a49500865b0dec030889d103a024c14e93f103f207dc6a881d91aca507c0e68da90bf61bec3af405d80c207ec0fc92a7005e371402e829d1b360cb445d8a311132209418b8d3d02e6373c522c5890b6528c60fd81f9254e37140fb88e909be1a6c2e6875f073a17ec6aa81cd03b235a2196d26d104623a418b869b1a7a4c8c0b985891b9d01760fd81f9254e371412b81f501262f2c59089d3102e00ac936805104d6137c6aa819517c100360178031183200241298855077a1b5c32381f90c7a07ec16682d3001a205c40a881924da203c45e805d065a4a9c2bd944b03f607e495394ef00a228c42d985891b8e37446ac94d70632378a518cdd90312373c18c94d71c150cb632386410c7a1914a028d7f00c202ec42b850f1ac6239c6ca40bb80c2539c518405d801a2054407881700620b4c166802f0012094c42a83bd0dae0acc02e832d21e202ec6c9944b07a61a7c518cd7b215a1bfc8628d368d3f133438081f903f6096401584eb0e3902ee87884c724da0b34017864703f207d431e81fb254e15eca258dd911d21a7c3688e0b0e5202ec6b0432da4da0b4c166864703f207d431e81fb1b0a4a9c2bd8dd1098a23a434f86d11bc61ca46ac80bb964202ec0c5405d80620acc60c88550c8e07e431e81fb00c23614953857b0659003601882d3059a094c42a83bd001a018402f805d1b3e36146b694ef10ae0144a86400d80620b4c0178c1904a621541de8093053a0acc0068d9f1b0a371c42b837b1ada07646ac400d80620acc1698c1904a621541de800903f207ec2638a310b6622e440793230dee0034953858d1b2528c6263803105660a7416981f903f616242c5800d254e35ec6c98c0f068a34da006c03105a60b341298855077a0024323863d0af6512c6ec800d0313364c6e7837b1ac1003601781f516be) (ReplayFast.packedGroup 6 0x231c69b82011a9d1a7e02381f50d3e23ec4348bc88ddf149c34f88fb17a10fde00480bb0c8e18f4003825910de15ec0c4858d02e600c41b7815108b607e422781fb1baa156c1fb84cf0056011c02283051b1e357416988e487ef35144378dd503f207ec6ee851b0b1628f46618aef012e00aa1b7c18900120dbc2c68d2886df00c405d818902e634540a2870d051a0c44003825903f207ec1b780470056133c692858b02d2254a1b7c25910de348c2938d15028a07e40fd8d1b05560dbc01584cf1a4a162c4eb436f9a360aac12c886f1a46010436483f70a1e34c4377947911e223cc94e886b04ce0dbc1cb84a708750fde0228d171a36113c22c8d2107860e6c5ef80971549062638b86470c7a001c05d825910de15ec018845b03f2113c0fa81fb0ef206246938de507ee133c816802b0622011c18280890556231c58a8bcb1092030455743f78e2e06246f28de9000e02ec12c886f1ba6349c018877908b607e422781f503f607dc6ed851d07ee350c09385d1012e240c01593d90d561ed44b6897312d20ad418282351b9209d4217897c8f6b07e40fa81ff1ab606940d1862310b20ef612083bc8313001c05d825910de00240fc81f503f607dc3da86e3008e09d4481802b27b2133c42c882910aa156c0c488a690ab133c0fa81f710aa229e4c1884b936a08bc50f48298c8e18f42bd81f503ee25fc4d8822f14391ed6018800701761c5c3bc86470c7a0964437857b0012116c2278305109600b402288a70e2640b418887b502a220a455d8097252920a66ea8d8111f620a4a8288c68f6b34a469185270f69229e323863d0af6229c6158bcd11f6156c68d82ab1a5123ee6ea82ab1b01229e0c488550ab62aec04b8c270a36149c6ee48559ba216246ec484b83f207ec01586ab0d721d423bcc2cd0f0e1de43ad4787808e53ba3bcc25910de1a7c3bc85271a520b4c6c7477984b21de439387868f6b07d468d8d291a5a345c36a82ab0dda4e8ca2e88f1253a14dc1338195163d1de6437869f03f207ec27e87791a3634a469681890daa0aac4eb8bf9086600ac033809724b234523bcc15105a6156c6c78d931dae29123adcd2705a6022234fc69f1a451d0638393188e2f02ec383940100110ef613181f7135a0d061188a2684c707d40fb8969131e08f44be40cd8326528205dc7170ef21c5c1a0844f08b6098c1828007006202ec06687870e810336299834281771c5c0188007019a098c227845b060a0d043ad94e50c8e18f42bd83bd03f207ec05d878713d61e7401547878c8e190431e86451a4a0b4ca0240bb83ea53ac02289eb1ab202ec692475b8f0e1c5a3a0c9a110dd1c5e227845b04c60c1406680070062002422a83470eb61c5ca7b8bfb29ca1d0416987b5118e212c94f8855219a53c242ac04904a51ed66a283131b451d066bd83131a6d1c5e018875b08aa116c1a38341089e098c182800703ea1d0435a89e512ea0b4c0628d8514061c5c1e94741819a00c43ad815108aa116c1a38341089e098c18280070c8e07e431e81fb10de15ec3da83bd0a3200ac3a094e5178a0b4c6c085271b1d1d0632386410c7a19143a0929910a921be0fc81fb099a012401547b5819a00c43ad815108aa116c1a38341089e098c18280070c8e07e40fa86410c7a19140fd857b077a00ac3da94e510de14e442ac8551b3d21bea7286470c8218f4322929911fe215614994048f6b21a45ea475b88aa116c1a3834104c6033400380311a4a347468a8d1b0526051418984cf03f207ec3a089cb00551d06323863d009215ec551809717b22f542cf8bd68683098c066803108b611543ad83470682347468a8d1b0526162c1898bd88683115422d875b068e191c3a0844f04c60c140668007006218f442a886f0af61ed42ad88a706820b4c613809715750d060a88d7b068234dc37f858b014e0c4ca1b48a783f207ec01589ed114e28ea437c45508b60d1c42a81f903f60124481802b0d7621bc3b494f6914f0b4c2c58d3690df2804a7489ca90ab07e40fd851b0f6a0124481802b0d761da4a7b89e5140a0b4c92a47b59b0234fc6ce82d30b160c4c608475b8e82113c22d8263060a033400380310012191c31e875b0ef21e1c42a857b0f6a1484436c51b1ba91ed6a72815103ea07dc3da85d110d3025c53c8aad018a2a823dac1f903f61ed242ac1f903f601243dac02b29ca1e760fa81f712d608ac4ce47878012113c22d8263060a001c36b88fb28964c541e9477988b61154575475b89fa07e4227845903f6347468d82930f0e0f4c024802b0eb634a429f93b127361de468b8d2f079606241cf8a0c8eb70a4c37f806d03f607dc290875b07d91e1e0fc81fb0f0e348c370804900561aec3a847878dfe01b40fd81f70a361e74696944b1a5251e43adc8ef025a4f3c13f4741889e116c13183050012191c31e84cd0d561ae4437469f85a6360218bc58b0626281a131c0cd03f607e495386470c7a15ec12b8007008e00ac1de8031001207d40fb83171a46347428d85d10a8234a414f82628953263c11589bc862f07ec0fc8257008e00ac48192a70dc60c5c6ce804703ea12a413a83b71aae07fc4b6829f0a123752254c44f03ea11540fb84bb1b8a12a44d684df845625f218bc1f503ee0c5a1dec4cf03ea07dc6928dd1062f156c4bf822b136103366d08d27000e)))) (q (q (ReplayFast.packedGroup 6 0x4360ff8d5e819304e407d86470c7a02e42bf845b089e07d404281d50192001c1858167010225d46ef40c983aa00bc02d8139014e191c31e80b90afe04346e6869b1bfe163c088926d1046201441482b91bea22a46eb84c50ab614a451c88e90192032c368818b059a38043948d5e915314ec20448298c8e18f405c857f03f207ec5ff855b1bae10249538519010243c46ef48058172116c22781f5061a36441568bff164603145e6469b821a37340ea810fa45e01f40f08d72821b07540178139014e1a6c0878d91021a0cdc4028849098e377a086c1d5005e016c09c80a71bfe20a46fa81af1bbe131c08641af8e0e02049f2410f8172029c09c81d50d3649b401786470c7a15fc4e788051bfe043486180810e26375c94a90cd0a6a37d2086c58f00b603ec6ef852328a2408c18888a327a24e24086810f035e35cc415c07d07de0a220d7c6410c8a06b42fe81af0c3629443ff480580b603ec320864503ee272c386833711ee21249e88d730c36377c086858b11ce17f44548bb714a206bc402469b80b603ec45081111bfe272c386833711ee21249e88d731bbe239c0864111914220ac02d858f02220c444248ddf0a46408a0eac02f00b604e405386470c7a02e42bf8da504aa07546b9869b0542254c14b8dcd1b220dec36e8d5f136205c44e787ff10562024088858f1bfd273e26384c51bbe430c6eb469b93964a0498d869a9397148c29685291bbe37d49968dd68d37029c09c805b1b4a273c6ff81d51ae600bc9408817102a49b440790ad1bbe272c9c0869b1be9272e1eb80030fba382234dc70b11d61c7c6eb86c3279507566d2802f00b6272c4eb9281102e2054936880f215a377c34d812d28f60f3c0ea469b8d361bcc37e8df51c0a186429893cb1bad275e291852d1bbe4e1c6fa41d5902a203c0fc81f7215a377c03f861303a9273e18f86f90b1e49224e5cda5010a04e407d80b908b611544a982971b221b744e589b110120d440b28ac693630c7c4d849cb8b1e26c64048dfe934b240c94a49a183ea07dc4cfc99f169608d4585499f848208ac5d149758b161de24b6c2991b21254e6d282a51be9253e007812e920b07dc68587930ba123fea1f88e891f707ec0fb839d80f204ba09bc1f503ee0e740fa81f7026d23ce6f282a51b4123b632f84710f9523966de829d1b4d229e0b6812a90d71c5c42ac58f0b163782429c1f903f607dc2e88097005607d40fb885312f2093c4c6485384820ef611589a884c70ef41314849810240b2414c52d0d960ac47ae47b59b260ac46fb4779950e2af40628aee82671de43da8133027234223daccf5027e349a3bcccf71a2a052c6a1475b88aa19043f647178c8e190431e86451a8635242c48d408ddf102c21c469f9a8a0a7c69c43f78a424db21cec39d14ee08f4544439d849208bc54e436b83f207d49de426584ca366415b8da284cb0a741528db88403148c87841899ae607846e64153800e003c680818919ee01e40a9844f08b60804185836b00b2343467a82d700f6341c67f86ff00ee33ec0fb8b6f1eca33f41328845025a203c3ae81b9279a141a1b5cf6529cd08060a98007031233dc03d807900ee1b5c67f8d0108b611542c68d0f06920c549ef820086d30c5498486a082a7001c0c48cf700f233fc680814119ea054c18a8d0f0622342c14f807719f601ec22d844f06d20c2c68682d719fe3404685829f17a10da6683827f0e5a23b43b487091a21054e67b8d0102a6342a13fcd070a423422100ccfb19fe341c320845508b21914688840b0c3617f41eb8c4682a701e467f829f00b201ec68386ff04fe214c435836b1a1a003c0fa81f702a60da4100811d151e08bc53c420183ea07dc5b8822f162d062600381891a0e01fc67d8d01010233fc189845501f6116c1a3820086d70b5c1b54153859a054a1b6c36d1a150626003818900fa33ec07d814103ee34240b3858b04322a6a100c0fb028207dc0b182191525062607d8d0108b6115467f8347062605040fa81f702c606220a9c2d3292633f20a0c0070282347c0a381351a0201bc69d414182a605340a08cf500de34520c4ca7d04562a4a09bd4bf15c902ee6918d290a3a3492018c6ab0d5a00aa003c00903120804003858d1bc9001e00380bb04b221bc1008dd3006207e40fd8137008e00ac2678ddb0a3a0e7415a8dc90a1e13049978dec873b07e40fa81f712da267c4e7825313b2187c0e689db036635ba129c5cd03220e746ad41378402349c01880bb031205cc6a18137000e09644378dd300121cb4323863d0af6116c22781f50c8a0c143ad80890556094c5e5804510d22f2426b8751179e1b7c2fc432d8ab600ec16986d51e3e146c93088e88403001c05d825910de0fdc100832d06df14842938dd0865b08041fb80bb03121c34146831100620dbc0a88759000e096443782790d3e374419686f100ce029c2c594368d3f07ec0fc80bb04b21a7c0158031031205cc1b781510c8e18f4003886f0af6156c0b4894e8d3f080401883f7001202ec323863d000e0964437857b031216340b9836f02a2116c2278047060a1a7c2ad90cd1132227445e83330b66231c69b858b1b09080601883f7001202ec323863d000e0964437857b031216340b9836f02a2116c0fc844f03f6133c0158047008a0c14377869f219a226444e88250666) (q (ReplayFast.packedGroup 6 0x346e693051b4a1bec2878e04835f18f43238579001234ac0fa81fb035e010c0b080f0835f34340db81af1b9906de0648d47027e375c0bc8ddf0a36019c05e8d910c7a191c2bc80091a5607d40fd82ad03ce04346af82cd009603da0d7c0c91a8e05e46ef858b1c1212e44d04179817a36446eb86d5008218f432385790192351c0048d2b03ea07ec0bc813103123434294805b0222024c0868817059a49b494e80f728fa099c02581931abd062622d844f03ea07ec0218161060e03da088c0bd022236420bcc63d0c8e15e46eb80c91a8e02f46c880091a56032c99a82cd0086343409f852900b60434088c297056236940d78df4821b1b5402093111e3d032605e8d91001234ac323863d03f607dc0648dbb02ba032c166811100f604340928dd70af20c4419c833500821b5499a8dff1b4a010c37c8d0d052e017c4338f1e8223002469580c91b76057405e8d9124b201bc68680791b4a0a5c0648dbb001234ac0ae81f702220ce409541119bbe1bfc03680c91b760024695815d24b201bc686852303ee37fc2c48771025504360048d2b009e13340648dbb02ba02f46c881f903f607dc03d81250056240c19a8da511d637d414c89de819302f40048d2b0c8e116c0fc844f03ea18f40fd8353060e0324065815b1a1a043403d811101ee00ac2bc82591b4a272c02f80bd1b220aa401980091a56116c2278353060e032c09881f70ba2024c29893931bea23d41f64111817a0024695845b089e0d4c18380cb02b634340258370821b02f46c880091a56116c2278353060e032c0ad8d0d055200cc09880c903f207ec0fb8ddf0a46174408680610126369440a825900f2203c015804f0096150c6af81e71b9a215c6b981730a1e239c0dd410d801234ac22d80bd089e0d4c18380cb02b6343429181f70ba2364401981310c8e07d431e81fb052601b437f90c50126003c9c980f711ea15e429d83ed1be9032e32381f50c7a07ec07a80ef009e15e2064c1f50c7a07ec00b94cd01ed02f60048d2b0c8e07e40fa863d03f6095c02680bd1b4a032406592a70056375c2bc84cf266a03dc6ef82f300da1bfc6dd810d02b6343401a829d218904360048d2b03f601340fa863d0c8e07e406592a70af203dc1798dbb04ae00ac2678ddf017a369422d84551a8e0d1c18b40cb801234ac026810d0dd2032c6b981790b0e36ea065c0cb1bbe032405e8da5001234ac22d8455035a06246a380830b1606dc6dd8347028a044456a41b7809a07d40fd82f302c203ba0c4c06f03ba3432086c0091a56013432381f50c7a07ec2bc80f705e636ec0bc810d1ae505e60658ddf019202f46d2807700e2351c686829d258904360048d2b03f601340fa863d0c8e15e407b82f31b764cd40658ddf019202f46d281f7035a04446a3815b1a1a06242e8810d0a85044622d845501f6162c1898083068e025462740cb819202f46d280091a56013432381f50c7a07ec03a807b1a1a351c0658dd70af203dc1798dbb053a201c8438df4819701ec6a380751a1a032405e8da5001234ac22d845501960bcc6dd834706260a742978bd4819314e40648519001234ac02680751bbe148428d8df51bae3d94a4680e526f903260048d2b009a095c0fc81fb254e00ac2678dd70a36377a05ec0091a5602f403c8073010201f46a38d7301960bcc6dd80c90e0e0c740048d2b01960bcc323804d0c7a15e40b59334821b0dec0ec8d5e819334346fa82b70191032e026864703ea18f40fd80f71eb615e2064cddf0b1607dc10c8b78817b02f40fd81f904ae0024695804d0056191c26781f71bbe351c2c589b503ea260c31e92a70af203dc17986ab120609d49ec822f10b2287a05ec0091a5607ec02681f50c7a191c0fc92a70af203dc17982570056133c6ef86ab120607dc0b982751bfe4f642c4898310b2212a004c0b90192351c2ab80bd0012369205ec0cb1a1a09e405e82a112a63734088837b1abe032c0f18d0c817b044412b80cb1a1a052c0648d470c8e18f405c857f03f207d40fd80bd254e375c2ad89d3164200ac028810c817b00bc02f8093102a203c096881704aa191c31e80b90afe07d40fb807b00ee377c6b984c70dfe1d7428381b9036e2ddc58180bd0ffd04460658d0d005e052c0648cf303da36440888df50a5a0ac4365869b1b4a017c7ae809302f209f234dc0c91a8e02e4004c0790012062e19a88fa822336440888dd70316155e0658539939634320c5c1f70a761742088c0cb1a1a00bc0a580c91a8e14a42ab925b1b762274288881d1b4a017c14b8092819703246a380b903f607dc037945500110326323863d017215fc0fc81fb014e04e40648d0d03163694088858f0b1637fc6ef84cf0e1601d434d92951bae14e401d855b1bea433444c882501960b34368802b04ae364414c879c8da307d4023896d10d11a6e03a804910de14cc35684f68223032468681390c8e18f405c857f08b6113c0fa811100ea377c0ea8dd70d361de4186853d08111a6e03a8ddf03ee02542e8948d0a4237d20eac55b0a362bbc04a8cc28223032468686470c7a02e42bf81f903ea07ec0ea8dd70ab628ec08841d58172116c0fc844f03ea07ec43792a7130228ec18680c513e1062e0648d0d0c8e18f405c857f03f207d40fd825900e621bc0048dd728c2156c6ff858f022328f45ad802b008a) (ReplayFast.packedGroup 6 0x2fec6e783418b1e2682187c0c9007a05e40ea8dcb0dae35a410c830f063b1504553430f9b9203ec6cd845b08aa07dc1a88dcf063e163c5c4430182c21b5c553944b0a7e0f4a0ddc58d06a106be6e58dc70a3a371201ec455037601bc22d8073068e01d400780c9089e12ec4d081af014205a4131803d06022fec43543019b42372414d8db684c71b8c1808272835f1154064844f097619040dd807500de26840fb81f51ff201cc00781f90c7a116404a81370d32188c2a081a5007a06bc0db86e304ea215406c83c68377098c22a80c9089e12ec22d86410c7a116400380430376240c04f80990a32043c1f686990a8200f49ec828d080a1f741a6427d84fa08bc11e898e84fb0d044be426388aa032422784bb03f207ec0388007008606ec13e803d04b200ac03881f903ee073404f862104c509f60388007008600c4481871e84a726b44b48249137907b66c782951b4507560ea82af054635ea0eacd7f0532366a087c15b02be001a064c45b08aa18f4322810f01920754037807300ea01c41a38d651ace34d46b6829f05260c4c6b88d630b1a0dec2608d75022235346bb85f90b2e35ac2ea8c5c83ab032408780070086027c48181bb0a8200f447b8d631ace0aac6b841bb86021e1a064c10f03f207dc0bc80c91ac601c40e681cb07de209c6bd8d1b2852363c04482d90bf6191c320863d0c8a5014290806d27f24edc6c040c98192043c22d81f508aa07dc037807300ea01c469a8d651ada0a646b8858d1aea0d4418f8597171208ac59c40c982f2043c32381f50c7a07dc413942903da0c3c18e83ef06e24fe40ea86210af606ec99f825324b209f4282858b019114160fa81f7150e08ac54d42538a32025c12980310ea20de41f6c26310a507560fb85d1037607541cfc86d1bb90dc6087942903da0b6418ec6410c8a35c414c8d650a1e1c9c30d430f83f2190432281f7039635c414c8d650a1e510c30d41ed904e07e40fb81cd1ae2346414c8d6504b25184287886f1aea35e46b586f524f635b40f6851d05120c4419a831d1a6907b612c886f1ad651846ba81f71ada14742e881ed061e0a3469a8311063b029c09a8597166107b66b68d7503ea07ec0fb8903050e011404b81251a9a34d40ff81350b2e2a1a0bcc0470179043e0878045009205e40f643178dae1d420f6c1f70ba2075c6ab8d5b0a36149c6ac8d5d0dae4fea0bcc00f008a07dc04b81d70a6e356492c8d5b040634ca087c6470c7a043c0bc850503da027c413809904a60c5c29e857b00621d441ba809f120614f4146831d04a600c4323863d0af61d3404f8519013207e422781f50c82116421d88530d32188c3e781a507950c76267890d13421c5c42a854103760222018c1f903f600c218bc37909720c5c29e83d2862f113c31e87530ea21b7c3eb425383f207ec35c86bb005507b60f681790a0a01d4039810f26fa094c0fb81bb04fa080c064c0c91b3d09f66a282991a71094e32086470c7a19140fb8089280a34dc101c58b0432050c54d41ed80ea01cc08786470c8218f432281f7012a1c8c0f68089280a363c29085d083db07dc0dd85d103aa377428d8dd506d64bca0eac2990a42367a0ddcda1053237920bcc10f02f201cca14803c82f3043c04f8099000e056c0bc8541007905e648181ad08b607e432084550c8a07ec12c850f051a00ac1a684cf0c3600140bc82ab0b1a06ea0bcc641035a191430d81f71b6e34ec6da81791b8106ee32081ad0c8a186c0fb8de51bba35146fd81798b161a7201ed4e51b7200f46cc410f8dc609d405e8273076e0c040038073021e04440bc81d71aa506de34f8d3a835f36dc6d0829f1bc906263848768822314fc391410f8602001c037807508aa116c039834702820edc26081f50c7a19142fc81110312163408794f7012a29f45648ac710d6094a0c4c111000e01cc0bcd2f303ae0a7c6a841118c8e18f42bd800700de01d40a08db71a76347c6d98db50b160752087c45b089e4bc405040c99bba0a646c240bd85ea524a04ec8911e3d00260048de6801b147c9914009801234ac006804f021e05e40b08189013a06240048d2b021e05e40b080c91a8e04446ef858b001a116c22a80731b4a02f46fa86db154e37fc1a8831f02862b1a05ec10f00e636940c480c91a8e04446ef858b017a3644290829917f10626087853d001905e60648d470222377c2c5810f001234ac006804f099a02f46c8845b03f2113c0fd81f7060e36ec06581790ba2025429f802b1bea0aac4ea41798192351c0888ddf0b16043c00680bd1b22113c22c81f70a4237d49cd93b11c020f2c6af839f1722283410c886f00e235ca088c00d001234ac027810f0a6601d44d2410f801234ac006804f099a03246a380bd1b2233cc0f68d0d006604fc02d810f022205e46d285390126080c9968df4821f06240648d471a1a04fc05e8d91006600346ef858b0a46043c6e681af260a0a5c1588da5120237d20d7c6f70dfe1bec6ff8da51c0a0cdc9e8410f9a1a377c29180c91a8e162c0c4813f017a364401982ad260a1bdc37f8dff021e36920c4c0c9017a0024695845b089e0c1c0b580ca82f307e40fd8259010200aa006c0c91a8e02f46c880091a56191c22d844f03ea18f40fd8dd70af201040bc8ddf0b16146c0d783071b76032c07b81450312003c68681b70552))) (q (ReplayFast.packedGroup 6 0x84499c80ab250508560ce82148a0b1a1c9bc43ed89e619c46c343e18ff203e21efc379097d0efe23291d8873f014c2fa93d286e319c499c436f8ad615c432443418dbe0a0218ec3e108820f7a18bcfb725b50c3e02f87b285b3014c48542cf80e24aa2132c265059e0adc1528f6a859f3dfc14e8f7084cb386c70e829f1c41062e0fc81fb03150506936814084c74efc94a420380ee04ba087c06f021d06ee36a8041037507b605e81f503ee381a0eac0410daa3c7a0ddc8e924c23c7a0d7c589121d062e12b804d0055054e0c9826682831b2447440bd801202f4041815303161b8c0998007001e032413a83b704ca01f40a082b7122235720a0c08302a609940c58133000e01f40a0418b831636e41588d7c83170adc1548d8e82a7020c01e81531a02342c09982ab19f905060418d671b720ac46be86e30266001c00782cf03b2354a064c0c905720adc6d740c9985a36e2041c083007a03240998153000e01f403f80770b1a23940c581411b6a0a746cf418b9a760a7469c4141800e01dc22a807d08b60d1c0a08597031653dc390418b82c62b1a041c0c90266001c01e845b08aa07dca0087050e0e1c040418349114d04ce0268262819300f49f880c7a9ce36646be82971a0102f60048081807a191c31e8081018e1b8c05e82f5009a01542bd83170266062c0644133835e342c67f82a31a05032606380bd00aa0134007805105ea097c040803d245e03240dd81d50266372415c8de483ab373c15c8df6826707542c7813283ab351415c8d3c826704cc6e581e71ab904ce09986470c7a15ec0fa82b91a4205943bc41bb826600b468494db19ee33d4687855b0b1e342c3c983be81931b8c9f740c7810200f40dd80c71a0603249f88d0a818f00f404081bb018e4fc40ea40c7807a02040dd93f1018d06ee0f68cfd19fe0a546814081807a190422a81bb04060d4404042038c8e113c31e86e3017a0bd402694d700aa15eca4d87d70ea50206320863d026e062c040922f040612e434c830f0f6a0dc42c3813f05b10c3e0fa81f71a12343c67b933f05b3163c282420385b21ed41b883410b0d020609b808100fa07dc1878d091a0e33dc1018cfa861f07dc1b8830f0b0e080c18e41bb8c8211540dd83518dae163413fd3df0fdd06ee13f82fb0376003c05e803d073e04da13fc1bb001e02f4098803d07da15441a88137010201e41b7827f0f6a0dc418785570b0f02241588de48aaf165c291855684ff342467b8d0b1a1e341c13f886b0aaf4b74811435187da06ec00780bd007a191c22d84550c7a1b5c2c687230e3e14ec383857b02ba0d441be84b91a26365c14b8daa87db06ec00780bd007a07d40fd80f7073e04dc36b8316873f01e40b241bb807a07e422784550c7a11640fd81bb07da02f417a804d254e535c1cf83170ea21d4c35787d7097205940c5855724fa184c30886ee8aaf07dc2a1890511e6155c29185d08aaf37741528d9e862f226c18b43ed837600f40fd81f707da1c8c38f853b0d5e240c1cf875106ea0bec29cc12f02c90fb601e8137245e190422a8cf086d7014c1b542d99a1233dc1a08d0e837700f435286e10dae1b8c36f8031026e0b641464137837604dc685439f8c8e18f406f857a85b30ddc1cf854307da113c22a845905b210e421d83cb009606840b2862503161eac20543ed8c4249f21cfc90503ee17441cf82b10a5636021cfc1f70ba206ec6ea939f0a3e0c3a1b8cd45056234da1b7c70d066e243218ecd710562358a187cddd05623612180c7190ba107b60f682ad054235ea0f6cd9b052e35fa0eacdcb056235fa063c2b9018d06be0f481ae837706ec6d182971b1d06ee15282b11af506be6e582a51b3504de67f829919f9032615782b919f9031e68582ad1b1d00f60fb803d02f2031c09b85d1035e0964039886f0e82032438981d4819300f40bc80c9035e01cc09b81f70ba21d0412c886f018e4f640dd81d583aa0abc1b7808883ab0e7c6f241bb80e6115422c831c835f04dc063803d02f203240ea872303d904de063803d02f2032409b81d50a8207b209bc537007a031c0bc80c928c201cc12c81f503ee062c09b830f03764cfc0d741bb8a8207e40fb8621039a00141578d451bca37741018d70835f07e40fd81af0056011428281e510d6356a0d7c1f503ee24f449b823112b504de0398519035e06ec1f68136837707d40fb8ff8835f150431089a1000a21ac1578de4818f00f406481f7037651846e78301035e174406385371b8e37242c489a0835f01cc12c886f08aa11640d79443063b49ec3098906818f14dc187851902f235fc039825910de371402094611b9e07d46e380c7066a242469e85972046228493692090aa203d469081350ef1031e0bc8d7f00e609644378dc5008251846e781fb03ee0a34092837f120634f416682fb008a408c6908d551142029c09a81ff1046031a187c073089e525404b890305190c0636b87070a1106ee06481fb03ee06ec69e806f021e049a0ddc0c9007a05e40ea8dcb1b36116c0fc81f508aa07ec07d830f00e20c040dd82fb1a4204d418e83511b9e0c7c4a28a7d128607fc01580451aa90c7636b831c8377116c22a81bb06fd0c0607d8d9b0c8e116c0fa84550c7a05846e48d2106e20c041a88dcf063e163c5028c11167221bc062857b18ad0dc66e4837506f2) (q (ReplayFast.packedGroup 6 0x353e78781471d1135364c6824514490c9613d832526260c725adc01116b5352e67b8a789a93011c04c41258042006c0924d479a2e0e0a6a2cfbf1fae0a647d84d43872a11720d5c1f703551dde0c0877707290dfe68b837e9a8308fc5b54d3f88d21964814486f84f6106c43783da8f2b1b7c3ca4d3d830e4dc2207c465081e4b2c69dd22310c934e6989832493631a344d84d37854a442210ac66d0902039c10a4d359812098461e4c858efe3212699c4650f95268631f89a09a63064c9164d2f857a119c3fd4b7588ee2dd23e6c46b0f990e8e43883a290b7004401081a88733216c3fd839905bd1f1e67787c7187934ae241845c9a53008c00e81249a4f1e843dc4d258042006c0944d238f0648b2690c6690c9215b42fc4ce78f06339a68fc3890741347601080f09a371e1432b819326e1346602180f09a2f03e419c92de979b1ceca5341aba48e06aa50ec49f14391d0e24e8bcc867f0cfc3a143298dc60ca2688c04d0dba09d2687c2b1227d0ca60238274864b0ca422183249a1b1b6438f86b10f1d342e38389029a0f01140d14d0585164ecc3f74d0380aa3bca67bc01300360262528c65f26e120a6026804b0785206e23f881b09791d963b2882881e733dc52880f29a03118c1704cffa66601ec037854299fb003c0d24cfb878e01441e24cf78032003c0794cf5804a005c0774cf1a5be128467884be99e70fcc4294cf1867203e2661c0490af931e661980470785317640e86248ef314643bc47c78e7e335a300c62f0c010b4616887c698af1b7436c83c8989f1adc35787ae923b21fc48e4c478d161fba61ad141212a0b6c7804c3387862ffc1394c2f8dc61d3a616c33b26bd30ae357874e984f070c0de802a9833012c02683c8982f0d341a38c118e1a4f625c4c66925492d6e007812891cb1a3c472481b9712161a3a1c0b1103506ae33781ab0e862d6a4edc67108fa276a1eec7a107b920162e3864884f309e4402490b903a11f40fa86710d3e1d5c4854c0f8efe2fe2485c90b0f812ffe1e186e7078d2ff603f81d097f311bc1708bf7a6e61f32411c38d10452faea56892297c311bc8ec4bdf920e11725ecc04503492f5e03b81ca85bb0af416e4bd5892e484a5e7c6690af12f3634681c704512f2e24b920c97931e842dd81b90c012ede15790fe975b38747bb82ad1ea92e8e7318e4d055e399a5c8c68f24612cbe3808b2e97130eeca584b79808a3d325a5c67329620eec3ed48c5969642744628e7896972d2c15282b121052dde0378073068d2d6e9ee80f90d1e1c245064b579d06442414b90a695ab11ec1d38ad49697393c14c8e60967306449164b31802e00a40d24b1f892e12f258bc2b3056e0a748884b159d820aac72f40c98192342c68082b51a052c2e28e8ea295df39bc741829f1d812bae1c6840095ab0bb422e4ac9a5b601dc9094ac788f6066c073820c957b026455d804504192aee0218098955f45843e24aad80e2072a13fc80904fd2a9e22b8304947328e47374aa58e3e202438187e89543172c3244a9d871e1172549c90d268d2a46037928a951f445c73782ad212529e603881d094ef4ecc14587e8906b230441a4a5180260742522c07327b128ee25092269473397c14c8ec094630cdc201491f8d1e129448f4a1f88ca1f2250ec7ab0fdd200623d88010785283691881a6940f128c3b383490e22214a501c4530619280612e890e93e715848ba49f18c6e4f5a4f6c2c508b9254e0fc838f244d048e091895293d71fe49ee49e58c2a1892445c77f1f39159ea18888b0acd276e0cd94c093b3097c1e149d7a42602ac47249d580fa0a324e7d213016223924e5c78d078d26f60cb819b0055159e32d873f0acd26c6a6792da934b1cb418349a18a9a239248fc91f00f248724c0c6a5285925d622e82c50ed1044e22b844d08b6044a4b6c457089a0f124a9c1210055251696d923303a1250e0288272922329ac53386c0921f0e3c01541bb852a06ea413c4a324391ea63d48826833f19c423e819f0d3e084434e87571217065c01549078a9615341654113a48e044c22e4905809a3d92287c0790a1d240e03c93d892034ce4108804b26a523ee22e83a7060923ce1c8845c91d71aa435287ae90cf11ec43348e780fa247a472d2db242601dc09448d98132150a46ac47b074e4092454c04f09f5229e01081d0913701cc144486f888a0c8a436c0b1059521ae9ee818901f121a6135830890cf0c1c42ac3a708b9214e34784a50fdd212e1db830890531d9c36048278f4a1b022abc66d0aad159e06185a30acd1ce61628738904b03ec9094823893a117240ec47d033d201e3218578900b1d64191480188ae0c323e0c47d04210a3e025828e840b146c10243f7828a0fda3dac1f529a510ce29084328bd71bc42f542078a4e081a3d9c527100d1d5e008875687db1b941f64793892e0f7a006c0610019033623580cc8f0f1684a65472b856220021f2c18107c90196032949683e71f0439540a983e602a23bcc0412411111e03684468ee31b9ca6b474188f2527a18cc03f06311ca623794448e4f12045fe419f8cda067a390c05317d50bf602682fc8e2f0a7c9ca46f9899e4dea37ac06b11cd1bbe24b92ba8da31194912469f83ea236234ec1f711a90b6637282d88d3701547ad464188f2522a2c3c6731e4d15c629f948c8aaf) (ReplayFast.packedGroup 6 0x11ac91b92ca92e707d4339923092b746e42b08f3888030e34217849308011d5635c86ab002e00944bf8a4312e607fc4ad80f70eaa3d0c1218a6f0e7e27da4b9c98f1336093449b8e1b12e638044c18e1d8b422372521c97f0d721aac521898f1336093449b8e1b0eaa25cc39f90149487256c1218e1c92ff290c121897e9c3712a44ad8e1a944f137c12089ac92b712a4121823f0482256c3c98a269c3b27dc00b8025148603dc0628ed89c37263c3c9824f12f9385647b861a94b325842d38a5889bf08d426f4e078cca13442698e069c2338442cb85891edd3846894858b1ee537ee0fa8dfa9c1b04c400b8025132a03c41228a2d06e6497a703c1f71c0d292e4e1822d132927f6525873f13f920be24b882e9c17125497c4dcb8d9e372a704c2d500c9381e34486488953363c2544e058d161922272c04109c9380633d89829bff12849094dfb8cce378a6fbc6970c9137d635986ab0e392c2e2958b0a9bdb128496d4deb86ee21626f4c6970d2a48c26f3c473097d379652c85a11495378e34392309bc30fa4a2f43ff8d4a0ffa6efc193031e2c926eecbe303222c626edc07327b5376623b85569bab0aac6ea4dd78812039434d4dd584fa0abc89e427da3160a9c8ad425384fa094a6e8c6cb055617aa6e7cc090e3233326e6c04128f91f5e33287d6961f0a943798157161d2b96033858b27312a262dd8fb324591d8602887608987130c5408ae504822a225d3c05121d10c6628e831896a31ec40014b0f8e364d6c6dd4b0782ba4d4a47fcb0711fe08d41158b5091ff2e9c1208b0e9123184c2c246cd8ab21b3447f85b680cb1bfc1498065112207523ebc4790fad372e16a8f1e862f0fbc18b4dc996021cfc5794dc788ee08326e2d2db0ba1370e344849725b5139636a84e492eb11ec91389749b8301c49ed4a8f951e0a8414a8e5e9b7f038c2be4dbd85e61a6a6ddc05f053a024a6dcc2f312091ff637b87fc84d301041344db5a0421da269acd35191536ce14a8e649b5f11dc5ba4dab98721cfc6694da99b52396474682951cd136a66d482ad0542423a6d4d0b1052e444a6d3c2b3055a427a272d24309c93696039828c99fb006c67e4da381ca0de418447d588f21f524d8c49713611f5e3fb87d6943f11e43fb84be8f93245c50f45538efe196c3df85bb0cf24b5446f88e1118248442eb87c90f8a10fc2a988869b43128c3f4491b919e246a6cfc70526fd367696587852825366e03c92b497931a045e443f780ce0fda3d9c29f0f651d5e0fa87568f2711d43c94d9988b607b439d844f0615365e019808889bb146c26e45e380ee178a6cac06d21b5364e23e89bd14020f2a6c8c2ab052644926c7c237048625a228ac6130a2936166c280f69b1b08dc4d64d8788de1f226c2c0210349360615a82b3054e395a6bdc6911af535fe00c800f01ed35f673b829721f935ee13e89ad049225a24c4c9890efe266a5e7c5ef179d22a637284fa8a2b01fc28a40ef8032003c07745758aea22a26bcce850a3a3a1a6bbd1770a3e460a6a9cd530bf135d62288449078935ce0bf81a49ae30a4c1548e649ad3095c6b44d6f88e64caa6b6c0b108b935ae7fe81ff1e612f161218936904707dc4114b17962e2f126b4c25b060d359e39d81ec9acb0b541698f329ac739dc15090fc9ac31b7c9d087549abf1b6436e83c49abb1b6ca1d4b4b88fe2d2a555ce131ce20544744414d829a2aac0a781591c212c5e58b8d5d053e0ad47314d5d962e399c14d8e8a9ab719bc2bc4d59871e0e445504d578ce215e26aac71126920c5a6a9c409079103060608b049aa3037c01545e18bd2178230cc853094a186496d43c787920f1c23d827293e727cc8c64c0d893e1fba5ffc47b23e92c1e11b824f04862c1a5e9c6e109e522a637088a896df01141e54aa395462dba5e3c449078502fe06180bf161121561d8885482ef0e340bb4ba3978e2ffc5e9829905622e8a5ffcbc705720a8c5d14bd39ca20a948424bc7978e2f4c14a82ad17452f4e88882971d152f1e857908d0542395a540c691049e130c1218a80978b2f1487b90ff057239825e2cbc51cf20a8c7384bc5854a0a8489f493f8ca2193c5da4359927e0d62562c47d03ea243e923890f08b92ae603a816a86b32b1455c8359178d2b166068bd306c62b1249fcbc5127d2e1e35886a50f192df613d910e86e3038c1b84b6f96e62e1c1aa8b7e955311f40fa86b710da23ca1edc48d07b50d661aa835915512ace348933b046e093c54b4aa395462dc41ab8b6e95470d6c1b08b7c93972ffc4e5493f927e2acc1b08aa2978b0d941af83671789229e00c88a6992b1cfc2378c9495730d741aa8ab89a8f11bc4454d418cda1c9a0d5c4a503550f7e24c847507bd0c8e1aa83228c0318044494d178b0e4fdca1a4ce7861601449c54323857a0c8a646c69b28a64ddc2be4bcd8c7a2f3405e4b8384562e0a528c78114a132169bb881f04191dbe3b7878f0d4a4a6a5ebcbd719ce32325ebc78119092dd6336933886ff0dfc9a542778dc609da549c77708b904960928bd686ff0dfc6a08b75049632fa1bfc13106fe351a46ac3f308691dde1fc877686ff4f7407c8709094a1a3c6a081f5026211dc58f92df1592345c6a8837f11aa2a4a6a8d3dd08ee2c7c252868f25b60fcc21b414d955638540a68e769a9f353c0a781551c25)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28e414b82b122610f461f2845c817748d405d82a705560a4c88840bb8fa60a545db402989321fa200bc01712fa29ac014893d1ee219c45c8402992fa29ac00b94471b1e125c04d868f1722214c96d866913c9005e4be8a6b0052134c05d8029146e3d3400f8017013d02ee6fa80298d56005c3aa802904e60222014c6b90d561d443aa802912b61fcc014c4cd099e1acc2a186b90d561d443aa8519013600a400f84d10d7a02ec4cd80092392478c8da91db0daa0f448f2878d0b9a17a430f85e11b9a2e443ef8895039a000c40786f520d50f463db87b1231a000c25c93b922ba0f44893498985b60b4c8ae495b802e1334012943523d203dc4ad89891e71266e35c86ab0ea2278a359c6b30d561c7a4cace77054e3a223aac97d0ea9262616d89ee92fb026c96949698a4214b474a410d852e04324b0c0891ae235f24a5c6570b76064c6ce486785520a4c1558e668fc3421484a829d1ca11f4e87b8299227d16a624b81f70d56005c160830710ce09d2269c4d3147a16a451a44d38b4216945194253a14e04d6875829f212503c608f8dfe81371ae4359809b1bf603c46da8995047e2582078cdfb132a08ac4e1409b81361ae43558a6b01e204d41298a591de612a2129c1f70d1e2e4425292db09a61f4c513413594d613442668d5b1bc903c6535809b01e21f8409a8f311bc904d609a8a6b0136094c3aa8a4b1ee11d566f28a6a84a729ac6f28a6b099a3d9c5e2413594d61ae4355874f0e9a375409a8969178904d66ea84a881e329ac35c86ab026a03c43a78dd50e9904d65358a4b14d61d547ae40f1813613442668d571bc9026e04d80f1026a350c53541359bf6137a078cb9104a604d404d899b0d721acc00b80250eaa37ec6da86611c0e198c0788b3101763ccc7ff81ff1c191d56252868f25b62e440fb84d1144e19b408184d30cd21d52129c1350136266c3f082530d2e29ac7ce867d849e090c4be4253972248c40fa8009299a02ec3f88252826b266c35c86ab0e9e04d45c887510136134426694b314d619f42bd80e31af519f604d899b0d721aac3a78135172252cc4a58a6a826b1ae43558f6f0ea1026e33e813514d6292c04d4135813627244cd813513fa1ae434389d2826b1ae435992a30ed1026e04d867d13361ae43558135131219047b88750931319f44e4899b013604d453584991eba1d0434793dd126f35e496d41358d721aac3a78cf50052005c26884cd034a2f145358687131204d491885810176002209ac6b90d561d3c67a801f004a198c05d8f331ffe049c0ff8f93026a24da4c4c0170052069435c86ab0e9e1af45c8866301763ccc3c68fff23ca07fc4c449fd8d721aac3a7866313c702ec8f449c98cfa272204dc67d013627263fa8a6b14960db65e28a6a817727f453a409b8cfa266c35986ab099e007c00b84cd139233d45e28a6b0cc2188c51b8de301361c7405d836d028e25824e4c67d12d2272433084a89393272435c89d38d6648c43b4844f21dd27263438a6b0d1e363c33ec99b0d721aac26884cd1bf619f46ab8f310e9e1a2c3f088d98b0e407c312467d9bf619f43158dfb03ea19b4918868b0c5119f623b81f50d721acc46c867d0cda48c43f090ef0ed119f624c88d9139219f47b549c98d721acc1bb87688cfb133c2668dfb14d61acc355849911b207d4312868b12e61c7c2a1847727da005c4cd827301121af43c6896924f21f748af867d1b2227244e988dd13c5266e516899b09321ae4359876906e607d47af866d24621f8493c4f5f9baa1ae46fd86ab0c4a1a2c7b98dfb093218ac35588d9090203841bc820d06121d847b5499b945a37ec7ce8f5f1f6e28b46fd8f9d14d61ae4359876906ea266a7dbca2d1bf63e7453584810d721acc7db8769202a1a2c312900d1baa1ae4355874d0b0e407e2f894b0a02b1ae43598a2d1bf629ac7ce8fb70ed2375424086ab12e61d34806d24501c2266a7dbca2d1bf63e747afc68f1722129433692db144f27949ee49698d721acc7af44df89be289c4b448d98d661aac267801f002e133446c4e0d926e092c4be4a2d932a28b45358e0d048e2582706ca2d14d6292e35c86b30ed236346c74a2d932a1ae43598769149640844e18a2d0c7a3eda516d021138637a48708a2c9497258452589610d721aac33186650e9a3832525cb9114953ede86b8a2d845e28b246cc71f11b13ece95c87da933743844a544d389a2133426981030bc2266a7cec7e112e61fe27b9c9730e99375626884cd0ce203b42bd494b9baa252a705c3731c153dc635c86ab09a2133467a857b0afa3dbe337874e9ebb3d7449b823b12d13d761188f5c978b09345e24f6b88ee12ea7afc7691b1b047c96f4d43849e36324d6c2cb1a8524f611b824d1279252e4a5823b13593d76123893c9e9b133c2668f4d297614747adc5251d2d3d3626784cd234e2c2c8e34dd584a208f449e4b9183ee2e4213ecdd504f926d6349920111c119f633d867d13693cc60fa867124613c9e24f868f25b64f741f980a29e3f10bc25e4ef58932117270dc37126aa386a6bbc6591a4527de4fb8d771d153bce9aa94b50ea13b5e16982089c4325d43f74e1b8ea250d2700c76910a535e6014801f07e64032537c68f0c91290e33894ae93ef35e4292852b22e5266e33585f8931f428c848829d1cb9260e23293c692ff) (ReplayFast.packedGroup 6 0x350c4c689c713c2263c35d86ad0d7e1e3c1cd883e931b1aec356825904ae26324c7c6bb0d5a096412b89cd131b1d3c6d44985853e395a4bbc98f1936441414b8e7e92df11dc23986ad0d7e1e3c4c28977107f25bc4cb883f12d526164c284730d5a028c35a898d0e3e096412b89a710ce23124c6c9cd13c226344e349a788e61ab435f878f004e11dc00a81a304ae269c4e689e1031e1e047dd49a788e6009c23b8015034635c40c789a6930b028c35f86ad08e61e3c23b898508e627444ff89a713ea20fa4ffc24312d520fe12c8257107d27d6121899693a3096412b8a1114da277441fc261131d142635a86ad0a1220fa4c2c9f512dd20fe0f6924708e611dc22f883f096a269c4c289d093eb090c4fa49d193fe271c3568259002a009c35f878f0f02068c6248fc51fa20a7c8054985802a007401381a3013e35a44c2896b13c227744c6c22b031e197c3c0899d0d562cc44e8498584c235c40c78193131a188c4c24d7184b2095c7d78fad053e3ee26b4c24312d60984129c25904ae094a4d3c47308ee25dc25a884f04563c9c4d347318a4e1cc26abc18f13213546858914105a63c4a41fc83f1a87350c35d86ad04b2095c3a790b122260a4c8a04d438d761ab435f89cd13c21e3c3c0874f233920fe35d86ad04b2095c6a180bb12d627844e3839b91da24b441f874f13c2197c4e686ad0d7e095c3c0878f22d643b41cd8ed69a871ad435685089a031f84738829721ed265e3c0899699eb096c12e84751ad2359c22e4cc994261e045384a6d94221e045364c9d892e11e49234c9b85520a4c7364443925624bc42e88111a02110c2554245849608fc4bc422f826208bc4d4824512c931fe6c6876901f12816502895c926724cc63f8fef0a523f8a63fc51f0a463f92499ce2b1c52146c716422f98fe08bc11c893298ff25e4116894698f707d42429246940b03f407f8a0493cf279c3c089fe9893279c0c7896e8beb27343c089e08b0317d42c04c2782464b7a60ecdc915812f165e28e41208a079c7d34bc5978a38b40f08fd4978b076c0ec8e88976f0d34140834697232bfc5c1c5a115ed2d1e24b86891592370c37781f708f219043fb8a1f097a0ba41e84b358f7e195c4414b318d1227f2326ca19194219341278c92960f128453545dd89ae19542ee4a1994322b6c326824b192528663268c9314324e9460e86872966328c2158b31193a207430e8623086a327c64b8235173e408425292df25c22b246248117193616140e8835712fa13fc009909b14862c1c89d4b318856118c11a83bf173e24bc810881118922b961ab88648deb4b2c93592d48ca71b64939464d8c9a2e7c11b94751941069e0d387ea8c9b2b9456d94471932326c50c8ac51942194c64e849708ee193447088ab24222cc4651925d0fe602e437a943496632864965943118de307439380e1158e18dc106921325b62c1608b801695cb2864562824d19412b1623b86670b262b741084653892e11dc50c868f14e9193624b84771432193464e8a750cee194c64d8ac5160a1a4a53ad2131592155a326c64d158a3262326cae50c9a29d43494b058b423262572c67b19351e8e3d387a30d812b766e18a370ddd194e3278c990ca62d14562d447049a2b6a541c6870fea12643f54a758b42326a535c6892576005c96d4a598d0e19943f581a70fd90276019829700be0274a3d42ff85da0bfc22e475f8dfe1d7c9818dba94970be423c83848d430a743504a3d8a4216bc98393988ed700d4294805f0ed528de055804b002d28d69098a3388924ce2516c6650d121214108859329a24aec96d80ab002d069e38487d90e5a069a513c07b252d2806252923293fb198c34c49ef82ee1eba289c72f015f02bc2a74017802e144a4f2c0171bb126c600b89b093c7005c6c949d3802e2802487c017121d272600b8ac4937b005c4de49c3802e309a3b2c0170ec9242e00b890a833f005c0cf4123802e048a089c01702251ea600b87a88aaf005c2ab418b802e062a140c01705010d0600b83409337005ca67497d802e4a0a4b9c0172819178e00b85e292b7005c998493d802e4c7246dc01711b5069e00b81a68d83005c360402b802e00aa3fec4c70ff90a46290936915c9081637f806d040a0a4249bca83168e2b723f4cdd111e24a7446347dfa992189a3e9c04909e9045608a840505111ede36b874e86db0db45c18b348f0f332463d8c7e8eab05fc919844904211d360fb866727524b6a35cc499188d1aae23880c5249919f622b844d078516a600b80d31aa115de00b80db2591145e2bb851689bf109c2158bdc89a7377c6ee44d1802e062c00344a980264e0a1b6c23704862c12109c4a12039026e34680f0803f1a1c3f34017802e0db45358d43003e026c109436d86da1a1c34c8667002e134c26f436d9bd2005c0fb81f509bd084e07c80170ff21a3c4b9401f8cfa005e04d801708ea007c1bc8499097613444be84a9002e007c1bc86b90d560384a2393551b8e1d3410987610611009634785e8803f0db44be8a6b127a005c90584750d721aac00f802525be4d8c094874d06e616a448446f58e761e1a35ec42f25611ace24a8373249d187e070830486db25f41b645e98fe64b42269c09b01f11346347893710a5133e267909f21620acc72c44cf899e3a341549140899f369c1538e7a899b)) (q (ReplayFast.packedGroup 6 0x262c4f294470466255a4fcc6230c4227e4341868114a527e646481f10202296c31a8a6304a6279611a8a2293c7131426585d9030e0644a58898a8c6b131426584c90f7e1dfc89a86348203132c26381b30bfd03fe239932081fb03fc08080fd177103fe63080ff171502761eb809c93bf0bac42a48838992132c44147db8cca1f6a4e1c57728da02da4c4cd65131126fe0258d1d034926f634487558d764b6a337c1f50eaa19220d3c49908f219bc0d349b590a6127c62384a8834700ac0d181a901aa2dd24d8c481267126a69aa94b507fe50d24cdc15b1575263636f872f046125f61558266802b00544d441a7802a069a3f0c0150fc1251e00a89468ed700543b54973802a28da3d1c0150f45244600a8b0692170054535461f802a187a47cc01515b9236e00a8c26907f005453a47a9802a2b122bbc0150aed16a600a85a8802f005400b4765802a27923a7c01513611b0600a89e28d7f00544de46bb802a270a35ac0150ec91ab600a890a833f00540cf4123802a048a31ec0150f51178e00a8a0c8aaf00542ab45a5802a266a2c7c01512f915e600a89728a1300542f1425b802a23e2129c01511b508c600a86c080570054015406985fe09ca00ec06927d1005600e80150876094c12d8509046207d40bb4231803a005421d825304b6142441182308a13007400a843b08fa2632129c01d002a10e200ec01d107d0056129801d095e0052258c63725b50a9e1548e6e84bb0a7472f425985360a9c726425393be007435a86ad04a5095e328867b0b4a26d2124c1030c4d08f633086268397057c96f410ba96e009e013912d052e3aea013c2b1053239a2011c47d06e100764ef801d0046142411e4023803a284c4ef401d84ba00741bc86ad0d76009c3a789f906ee282452a86b50ed2095c0af81610396042c01182490b1e47fc16d90f2804709740b0801d06f21ab435d89df004e1d3c25b84b1047a18f432380bd0afe008a124cf9f05b63da211ec23d0039042e12e816102be00740858ed51a2a08f625b84b1248d042e35d86b504ba00741bb876914120de44fc86ad004e1d3c0af816103962954085858f137e3d146968497096e491a0e5c25904ae02240e582db1da63cd418f8efa8397478c893831f1f25009e013801d839628a400e8a67049208f463d84a5137d007600e81cb9452097435d86b50d5a1afc0e589110af24e941be90211449072e5148691047a072c4df4a25846a26fa00ec01d04b9072e12e87f9039500763f8801d039608c200ec4850039142612c82570a1204da50cca8f222e42e414b8e9294271ad4356825704b21c7c266499188de50c439f92ac899b133451c9093054a43aa31ec63d248d257623d817684bb257412e824b145109764ae825d047e2642508c929125e21cc40894208843108423286d125de1104901425d88ee07d412e4a058cde1f6a500c26b13a51b9e03980470dce3d5a4f3c5fb0c49049603b89e7024916ce2c585b293ff24840d249f58dd21d824f3c129043a35b24f0d4b10be20e6a4eec6510f02245c44949d18446088431b8a3287730ee47d049cd8bde15d24e3c013001e07424ddc04715f50f8e1f783e3030926a60fc89731b31269e4d38b0304822dca4d3c22b046a2c7213ec27d011126264c48f06933b1a3c50046ab8cba1aaa0cac1951aed265e0fb8a3a931f149c58546a180be1a824bccc7b14591af624986bc84d31b54134411388a6044a4b2c64d1689144e2b785128e731d1439c439988ce0e624a2cac9128921be246886e81e7229c079495988b235621eec41d07b918663478618928f1a2c3f0c4790932069e3f981a70bd11dae9e08b0525bd187e3f88a588907120c3a592d684bb096c12e8ef4877b120430f424994ce09244c842398daa1daa118c231048208e2129c71f04b2094c1289109053245a2128c293055644c211cc23512c908c61de8978845f1f8414982a91cc5005667a801483971aec35a8c7e803b007435d86ad1c3500764ae81cb18f6009c00e8131094a08e20e5c01d004e353409882512979009e24c87f308f2491c31e8d67294d00761178c7b094608bc2428231004e00741178c7b093e072c3f881311a5228644df81b1140a3d4249cc3bb08691e762be854e848b177c72a423b8936102a117c25b04ba1fc4117849908f211745e6879c845f08bc12281f7193908e611c89a9127209444dd4239847208f411d89468473289411c8958931b15e451442918b160a424b7c68925b525ae32b877f0f9117d639d8d328af309044c844bf8712346a118c1f704610e6e3f8858684631294923401589320052063c5df280d008e2fa89f8802b0e6c63d80150046007412d825d08f2117400380f703da1cec32081f718f6096412b84bf018e25ac4ce823113b912fe0f684790c7a1cec3ed86472736356a1cdc6ad0d7e20fc1cd847308ee12d43c7896f1992405c6ab8a12873712fc1cd825b04ba11740fa873b0c8e0074003863d002a008c07b8579002a007429e809e92df005401381a28beb29c439f8a46897f0e6c4b784bf08e617d435682590d7e095c3c78977138e45c416a90f48beb096412b89e70bea2d5c16a8e5f053a424a25fc4bf12df096c12e896f08ba095c12c80c713bd25be25a883f93be095c12c80bb0a131ad4356871e873707b4923845f08e611dc284896f096a) (q (ReplayFast.packedGroup 6 0x271635490bc938711244eb480389d615f21cac9b707290406401810093830b94178845c936f1ac435b8e00918302845d146a38cce2302080c1010d45200e08088028fff04043ff49af935e092c57e49af935e2bf411f8b66935f255ca3a8cba935711f44a84399a4221efc69990030c620e624d1c9c7121d26664dc862489cf139c3144993884e2772479c8f313dd261e20c8b7c92af255c6754971830e4cf24abc24d15f925563bf8ec723850a26a52828900fa52124a8c6670b260844025894d893a26f405592ba929352c44b9925c928310ec20348ad8e1e22b2080c1010486261a456d27d25861f6603d94668ed72324909475b893e1e943f745e38fda1d6c22485e30c921cbc3ec44c9892e1a34264882e8ca31a342d282288b33035c074802a898f12943b544c58d1a16fc33681f5044628d4a3485a4838b49944b994868203261c0808993038a29cc26289930ce6251c26345698d1a20bc24b925d296213264b992da898f093c4c982370ad113160808a60838b071453043ed8cf638720e2c987046e261c4cc89c1038a194426284c927864b7c1f680b90156169407480e7129a22b44a043ed898e07141f6909b12a9131e34584a515924b7c9e181c512e60fb44aa85bf0f6a163a1f6d2df01f607144ab8971129222fc93288b112a227e42cc41c5a786071c0e281bf25be15dc08b88c913c619442638dc7041a11f41f6824f14410fb64ab83ed1415131e3e184c5098e061c029819b0f22268c3bf8613235d268e50b8a0f084e50424ccc24d130d24ee49d93c292f3275c9324967a8620d5c69d49638b8e06fc0cb94828b33131c264867b0b3124ee30a93dc91c72744464c11b022e00aa110c4a1024608823f0c4cb093a19b41109213037a18fc2bb89c313c5132e08d94c2887f10fc4434101820206cc4bc89c0820326644c38993046e131c26586790bfe49a447188c9242222ac126824f12c604042b4c39b13550406080944713ca24ea080c7e124ba02e4a5884850ce6131c26586790bfe232445585fb02021314264864f0ad21cec7d94963898a13244b189b7138a26ac49d866d0ca2511c6a09263135e268c05c873f0ad1258e4b18a21145e252440e86511a82282c4f4846b28621f2c50d873b06e2038c4b3844913e2484a4b1c67912c61a4c5048955288e28fc2d08a4e92c7193c328896294131a3c4dc49fb92ce4b7a3f0c39b135d19ae33587e093cb1a3c0d349e38b1e426a4b3c11b12cd26e623b8497107d26ce24b84b1290d26662e685fb020218924c3c10114d125e60d693c2926b09ec18e439ba7864974a58897325bd04061cd8a2b0202175e33090d6820304043138935133218742eb8987136d175e4bc85d7130e28b44e245d78bae1a1433286989333370c4c5c6151505261e115897892f7198c86b4979932651d449a4963949a511c4b14971898a132c4f14935873628aa2ebca090737175c1cd8a488c334b7c1a186188baf09044c994b30bae08d44e093c325be01dc49a8967822e163c521495fa98a167249cc04f242d232e9bf92970d4a003c27b48c18902232c06a821101ce24421f6c4c509964b2c3c292f6873723041f686870736154408084c5098e08d421589c1094a207496d8ac9257625e450a85d914e61d4c3c089fb0cb61f2439f879910a64e348eb85ed23550fb61cd81010c4d0e6e30e84a7020213142eb88c10fe213e42158665090a0e6c10883ed127245fa49ac24b12bd230612089929107199c24088cb01aa08440738635894a242a30fc4a30c3d175e2eb8a728bb3199c24088cb12e60842080c101296629ca080c6230202175e4ab8a5c8203175c46085d90cbe1efc080897b0c46370c0d681ef0996131c5278a830c421e6452d86030cfe220a2ebc5d90efe230432c84c5099618d42eb45d992f617644604635918624a48e14101918207bc0808935138a188c31089b7137218d433f89b2926b094c4bd48c192f60404460893504a6271249ac7a914262662460c10112f6230426284c9126a24ec4b38667274a498ca2389a3017226bc32d88ada8621cfc49588ad0ad124d64bd88c1098a132c3d489351452195c3bf85d7118624a46c389e50f2625c24bdc8c1098a132c4a486231442261c4bd93a513d252cc517865708de1dfc97b91d8930f261ca598a2e930f188c5168a20918328ac08084c50996131c1298a830f3208fc86b86230c96199c4c3862112ce262c6e181ad0c0622d44cc877f117e175a2ecca830f32094c08084c50996131c4e28dc321ae188c0d6864b14be188453186030322232446085d8945b197c26284cb23861dfc97b488391062322514c7a90c46261a512c6890cce1a62511c8b5117d284e3108b46941b121430f4a098fea28aa4fcca571492168c4af49e58fea25ea4abc4c509961dfc32b92f7077d18d632b8634820313142658101118208d44ab89e504a627e44bd8659032217624fcc253046a131426581fd07361dec2eb86550466286c4a494b512f527964ab8623046a094c51049578c42188c08088c112ae1a0411a89e50c9627e486b8a2093f3192c0f884cb09922cd486b8a2e93cb1a0411a88c103e2131426588830f7e297c51785d90456061c83c899892af13142658a5b12ae298c4f1c77f0cae175a4abc95713c504063118621119227e4316810114b6255e32a86591482) (ReplayFast.packedGroup 6 0x26e40fe830d156e326464084bf19a519ee1868675846e2eca2f4c30d04862d7a1d1c243046e2c22186c967061a0e8c582824d16020c34028824d15820fb457b43a394fa1a44492882f01f6126434592db035a53240fb80510486093453f8a7b091a10741d184790fe652a42f487eb06a61d6419f879926de1174430838710f10e8e028832794f62a341f68a86861b259c19381f7299220bc1ef868b09322b2496d81bf0cea11dc47185770d7a371c0c389b90cf6193461f8ce919c2323c20e8783061a119c1c483a311c119ee4b3832703ee532441783df0d1619d423b88e30d7a26e4562867b0b420fb461c86f518351af61bc8a5287bf126434584790fe61d042f483df0fd651dc19f843725d61f5233ac967064e1a4433a824316da2d8c1f68b368ceb20bc24c868b25b606fc464847506f24d0c0688a5304d60c1448c830908ae2a6435286df07960c2c0d08674864f0c9c11b8b8a864f259c1218237064e251c3398b10864f08dc5e18967046e2afc19386bd051620745cf8bbb16f610743bf827b12e21d4c5c2873f06aa444c89b84b922010c8e246832292e32e7c23b849906f203847b58dc707760a2c5bd83b704f61314882912f0556424235ec64f0d7922be33683890f0234f4a4346bd973e2e5c20e84bf07121e045dd897126e10c9e3d58a1d0d7a08dc5cb83270ea62e1415e873f115e0d4c4c8826116f522be5c28b9708ee2dec642826106aa427a193c237172e193c449892d115e35041938bba957f08dc1218b108b9f09342e74ab799b215a45af432384f60c8a3e5c69126961f2a53ec243049a29f255acac3156e2ad425f8abe966b12d422e4b0f8b422d8a585ca0b27b50ef623b80e1077a339c6e34b07883224d2582c673128d030606180c096072f0ca188b8490972eec5c294ab0efe03845cb87c51b8e1cec4254a5f94be153a35ec499085e1af485b8ae58e1a275252fc73708b910fe3f983de842b10fc10a4239852e08e2034c6e300d1169e2d08a5e8ac7169c2b1497d8d9625f207fc49301fd26f624e89bc933701bc4cd48fb86e635ba231c909058212541b98d9908ea23ea221c46308851cc636487308e9b1a143a64add883a349a56bc52d161d06be29181ae86d30a7c1b4419f83ea067a562c64d19c2320c25f8cda89b708dc5d444d9995a1684659431b86361fea080c4db09b2040254cc2c3058a153a2fad2110be90c4e7ca912b0626458a547cf170ac245f2068c0dd01a2290253ac27b222529c62d292da930f118c5724967849e29c24b1c46512cd238e346896311c6036c06788c90b4a088a471c68d12c6066c47185a51192261a538c69114e21fe411b8243175229ce1cd8b5294e308dc49d8ba8833711f40cd820c946b08dc5d04215842a2b7a4c3d21308a6261c51a49a591c248444d24a6d89263c7a535c2b1214d296e52d8088934b2b4c4498b008dfb26943b4409d8dfa0272534c2b7053a44c2533c2b7055243aa531ceb920de076480249f993f24142530c4eb0a85297e33d932894b7364452d4a5d8f6247b252dd0fd0532456a4d2c2c513490d3e0c4834e94b31a2c3ee861a94af1e0c5de46bd8f561af252ac63727550c2e486830a943b1a2c50e4a53892e532421b84ba94770ad415c8e76827b3e1489e813d1d110c2e18587688ceb1a340fb87f310a619d4963429b9476358c159829a949f44248b48299214d29360448a4994923a2414b910e94930ab46d94a47892e1a340fb92db0e9e02cc30744e18d4a1382426c1f91099246648c8308930b02344628867130a393214dc29b1cc91f3692887cc900f18e440347a38fba1e8a1afc35f06ce2f6a520c5a527851e8e39c87a2900b07e4402430b858a0c2a51fc2c127e928ee744910f053a44f251cc481042128de3998a338166153a514c42b083a28a2517c1890fd928b60e481c1005528ae0b98a1a9453109c6364a21997231dc3bf8c70936325244d84a1b871a102a3a2c7490e8a08c250bc53b0af90e7e2bd839f0afd176e1d78d2a8b5b1dfc2ed45a78b4e16b466849d1a976263c7ad91a681ab03544e84a15a9aa1ce24e8c0e70b49261e31d80b692b700842e38e02929303544e848d38d1a128490992db037e048a21fc5a70b5a329a1edc41b07b50f6613d83d885174ecc14586b880a310fc02887cb846e2a7a2e7c2371531158e5c18af2887f0144348934a864f2ee4186c67b0b424b5210ac5a115c101460fb868d2992284c240920b042a1284160921325b604844a485a501ce2b1c1068051061a11744428326842b284c10a824d087d131618283090dae234a21fc68d092e4b6c0df920b105e5324262843f123e2bcc3488acb15b62e444c38ab0898b125c56484810252275c00881a31b8d10fe346849725b606fc56481f7158e256c4eb94171b8d08561268a13049e482c24094c90d1a07dc56b8adf0c9e0854252839b27862b2441f8ae915c61efc25f8acd13ae0494570820d075a19ec2d08547268e1a4c39d88df11c222ac90885631e3a1f2c2e7843e842b532456b868d2426088c10a845315c613142d294d1158e2ba425f8acc898b035405b863b136112fe20884be842b085426242a7854e424a509c24d141f090c5454a0b8036003c0d449f983b23f8211dc28704750816020820493df1e0c3de49e98726102a4e8c0e700551dd63ba81830b95)))) (q (q (ReplayFast.packedGroup 6 0x107c5f2464f8b522462012c8e1197e193c5b5802504562f0248dd3771e8e058a409c81303d2077c72348139d1e077482543df9fbe3f5c3d88fdc804b07dc6c6802525be53241ef443d887a204a3adc5950eb524662be857f09de153401548e1846a2f041cd884184822daa228d42b08150e46228845707222eda0dcc7a1083606e45e492671269065669f88410329237e989893486370c6c87b48d9893e4ac485b8ae50fdd05d633f8174915f19943fb86988b5b16ec2d6483f8af23d840b647ed946e214a304c7ed0fd616543848189107e1eba2f1c6090bc520fe30494d490531a34538464f8fe6193a3f0c44506551f5632d94108deb11f43e081970aee4ce2349c63d0fdd19e61c683ca8ceb4a541e68ab88b9f10ec492843887a30c345618692864f0c3437a869100a21d044ab8679061a19d410a824d064e173c9e1881d15b22bd457881ad07a11d061868675042a014412782430e822d243ea8caf1956324440e84db0f4210746548d47183d1d0611b830d0cea085402884990d26207466a86790e821a3c26d93c301e22b2445389c713a61afc46c47418fc22e745da8bb107a31e8420e922b123650721d1c74105950c3610a830d0746093c1268ade87470e8c1e8868f10510f4618682150b9d0e8e10a8327061b20fc1d1839b0d1e0854186824f04862d221d1c83f07460f4410a87d4907f19d4028883f0d264f0c45388ae91bb1e844ee48d9894a07dc23b8dc708ba22c61658ee9156d22be96f868f094a19d40288a990cda212e4a28a37156e153a41fc675042a0e8c1278237173a2e3c5da893f1742104425f88af17611f860da81b317390e8e10a83a28ceb08543498675049e093496f883f08fa0e34411819b01622b7c53d842f0fc120fe33a869307360934127868f042a0144348883f12ae2b3c56f8af5129626e4578419ba786132c96f81bd0aee066c464483f8cea1a4c2d38a98905326e454c47e19052066a3eac24f146919d610a867484f3127c3f7827908151a4e121821516bd19ae0258d848c9f126440d83d085bb0d5416e45a789961f8408b855713c6163c22580db0aee1aec9d345a18f0a34c22b1c41506390d865c2836116f5136e24080e116090856127821489b311ec41143ed8d1e12944e7430d8cd62a6217bc42f05ed085612682150486136c2b18a7300a2085426d856307da19e496f80fb0c9e1a4426c869311be23844589211061a169c3ac83e087db308c65e83ed1961158e34780510d2226642b1867900a200941218b0f166e23745b6456380a2009434782430d2226642b18b6889b7085426d80510d222afc2d087f311b1168602887d5046e2e142d08679046e23745e147d5846e2efa3afc8870a8e32ca3a0c33f156d1bf60da81b315291bd63f992e31531130e6d58ce887a311dc24c81f50fe650d4a58925d25461d044d4890d0a0600a422e936528e1009634784a515924f0c96f81f708f200943a0833f07a1085611b84c30dea19ec40e86fd152e2b8c1cd8ae900a208544d746fd8cf62b1c23d823701c208342638ba88deb130c11b80510cf6120437a89af159a2a5c252868f073620fc574894b15c51bd6028875e8cf7090c5a944c380a21a4433d86f518ba283c23a84990486193c1bc84bb081a2afc6c693c3035a2d9c33c86fd11be21d459d896509862caa37ac475093208dc37a81f50faa1f2c34792df27862b240e88181147e04923ead3630c5635043ea46f584862a2c121864f06f252a45b386790dea1bf658786928deb2384908855329562cfa33dc2370cf621641bc8a0f03ea2b1c4ae8a9f058629ea33dc2370c9e014459993630cf62bf433c8b83134a1a4a33dd36308ea126402883790cf6038453f8d411b8e1bd49e184c707e62e9c4da86fd0d4a246237acd410c9e2efc425892911862e5c37a8bba9097350453f8379059a2f0c327884a9667090c545847509320de4a5484bb157e1a3c6c692df27862b2408b81bd0d760fcc2bc89b506161a9448c8b09808e05b2582d3c325be271c284820c87b312341ec4ac585ca19f2561c0510d22317255bcc4f10a5154e1218b6c842b08542a94a9980a200da546c8c928cd2a1623d88230586127c1c681f713da09b4135863d0d76214c515946694ff0de47b54a7b8d764f0a3afc6911a82189237ac7831a610f7621e887507b90f6620c83d88c57125c07087271b8e18dc56492a925b5158e5b083ed1665130e3d089348137534404d430d996a50c4610409ba66e52c2028c051049a2bcc186823700a2026c5d9432784860934542405180a229ec2b1405194f61bd4186869125be01441cd84c3004a0ce4a5440518dea0c34469802d25be128434692db1592093453d869100a217ec3a98c1d23d21fe419389b908ee18ac30a86130a324b048e48339068a4574893875f157a3ac2193c24d04860c9a164ca370592153a53dc6f50d1a03c41864a538e5e1d424b8c18728911bd637a87ca92cf093454f4947970a1cfc5e1492589364c8237ac24f0de916862d08bb88deb08dc37a8ba885930b241a44879823204740154861885a137a3eac64d172e2f0c25f8bba8deb2afc582830d157e08dc2318bb9170a0fb45e1446386ee0b0423183bc8cf70ddc42c82c1077917a623b8daf269a15da231c0e108c50c3618685e9049a2bca2f4c9670bd21a2c33d94c911c6) (q (ReplayFast.packedGroup 6 0x484c34e93c302420cbc41189a287731a3c5ea43af80fe014210ac03704290eae35f820c842b0854121823707a2259ca238b10842b093c11b869115660bb410a8ba0870f11cc53642e3924624ac440885d070e276417143a382da05a41a8c06f013d0c360b4931702d90c260728308822b0454200430b8e6a24f2176c02311fd0ba617682eb0af900de01b824f0616310c186832705d10c36011824316750c2e01b8c43061600dc1f68a7c861700dc1278c4c85d3085462542cb8d1e129496f81ab8c0213ac1a88542806f00dc0d5830c83cf11d435e41ab806e06ac0f3944703b50b0e34784a50cd2139c4a2424791d6214a0d5c03715a6091c01b81aa848f1a3c2528037061a25e40f3c037049e31d20edc243167d06ae1238b3e834f27e40f381e11f55062605d8f47162d03467258e9303b638da028c8ad2866214a01bc4a5049e176c161847b00a203441bc8859006e12ea06cc68f094a4ff43a18852806f4f0c252868f159207440c192a9081a271c26d87930fe607dc3488327006e19a432484e70772368c121873b0ef6036442987990f7224549088f3681a30b0c028847b0d2206243fc83d107fa1e2c312405188f64b7c08b868f094a014449d80d1035620a40d3837904d610fc182874908ae1e8c42985950596068406c83ca85971e341e5804502d90b0e96f811727861a3c25281f706160f441618473034e0e8c1c6842f01fe216435d8bdf19f6236416582e90d4e0574959927287474b7c08b84a50d1e2b249e189c70746131c4e98c3285870c2c33d839b25be045c252868f15920b0a185d2df022e12943478ac9278607dc02881bf105216a418584730b0619a45c485bf034213bc5ef85f9075e0eac02b81cb0975160e028868f034e160c47192df01f6090c5b68b3712ca2d9459582bd08de12341aa827b17d64762185c8e30cf506ae348805103560c2a273c64309cd106e3d0841b126a24743dd45db8eaa176a273c66909ce17e23aac3ed14251d0e597942e87db11cc34784a503ee4b7c2b893c315920fb469280ff03a1176e34784a503ee2a0496f93c315920fb423e86ad1a4a05dc02881d0831312940fb80f927ba062438482c511e515c602884838ce2521c264933888ff105c288435b86b62caa185c7f912750b0e0cd86bf0d1e129456493c3138e274c96f847d103a2aa41d189ca83570ff43c5830b0f1211fc0d5868f094a160c3d184390586214a185c74b07364f0c4348f66858703943a583fd08fe07dc40085db04d6120c18582c30e1615c2328c357187d180608d88c90b52200a2c1c4a50e8628743d581c7145515c632885a50c36171c46445118f4225aa0b1c797009601140b143a383ee0f941d1845c89670e242468d2f0b05119e3c087b91226245445a92110c0110a6248939c85a30e24233888f05a221c468f439988ee3212168c7bf111a223c440921105a10b7e5fb82de804f322c1cc8377004e511c1bc8025187a33bc69a8c6718122dac233865f0f02224c494892b10e62174a4c81ff05b90f8648686a524a50e6665f8c8b073200946774399924a3634492802706a6107c4208c67091625fc4fd8ce4872b12743aa42a38546397487382a521210d3e1cc888e85733aa475e851d1d3909c6225948e80533a340f18fd8804f0d3c01381cb2786009415c83791b1a1d4c3e392df181200a43b685111b5100a6150802913aa1a9413842b9804a009c1ca83e127860ae41ba868f094a2cbc4ea8c0913d6009c0e5834f278612940fb87770fba270450c4395804e0ae41ba8c09069e4f0c1ca81c308524d2491788528853009c9e181cb069e0ae460483950386071c21484a503ee2e8c68189c10eee214ca1989f70a8633321cac37503964f0c25281f7123e2e8c4e081810eee0e521a7c34f06f210ea1a7c02727860d3c01288d513d50d3e9e184a503ee12e425992df27ba03e419f8a928573009c34780f106f90a8e1518299056239b2151d12f052e3afa013c025124a0de41bb87530f8e009c60482b91e8e05840af834f054615c469a87c70ea63bbc04490c10ab6335a1a7cf4728c2226c50e8d3500090a8e1a782a3055e0a5489642a3a1c60a8c847434fa32a42c414c9112857324941bc82b90eda009c01287530f8e0ddc6d4870713aa1db401287c70ea634d48588e5903c2409a15cc027004a24941bc87c70ea60ddc604802904e209bc352800f051a0a8647082a105460ae473442a1a25a0a8475d402980520d3c15682af1d750d3e74682b1232900a685890e305723962013c025124a0de43e3875309320ddc25c8d35004e1db4014815f000a52741a786a7154900a624c8e59154a1aa435286a70ed200a4a4e87af07e607748134027804a24941bc8377097234d460484b30f8e1d4c0138f4702be001427c8436804f002424c8027134a042c138826f0d4a1a9c008876905964d9401449a5a7a2378401487352649009e0048a77004e52dc138826f0d521a9c00880131359266603b92ab040524964928cbe91c3465474682a5222510a621488e117e5264603f81cc92af0af44c845398022003c29c494f8022253a49fc097012a00aa492c235178110a6211842918e5176e4008ac50bb521a60bd8772887f0374434415d82ba4b7a012c025087e32fc1208b6b26aa00923fdc7b121490f6e3fd887707b5246640285a891c3) (ReplayFast.packedGroup 6 0x5e24b8477041a4ce431b8bd525b6045c4e380168963083499c92a90961089624b847703ea089424b84770c6e2134a43481b936a168c4d147ad8856076a366c383004a1fe230fc47b08ba243c50080dd08962a9a184c0e50afa041c184453f8a7e0124a1d44298a521b3208cc49b0f5a0462061c655117e48b440d80c285db210c214861f1899030e5a981870f8100de1768037172e1a240618c8f11aa22bc63a48d5806e2e5c0618c8f0736090459f40c392fe32241768037172e1a244c48b3f0f5231d4232842b11aa321c32b847f0efe47646378929093a254446193c31592120491681bd1836061c94885770b32030a46ac2ed0c462352061cc8101862b4a46acc8312fe322463e84ff006e2e5c1768989167e18649e184a50f5231d4215868914561fbc46a91810496167c56989fb190128ae4bf8c8918fa13fc01b8b9705da262459f861914561ea463a87dd146a10d42d3824b15a528d61768037172e262459f87a918ea10ac4bf8c89230e092c3d08ad30b4e31ba515c2ed006e2e5c4c48a25167d26260fe87c305da090463a8989190e1e44005877f03221fd480b49898bae0bb24bfc2ed12fe17344c487c314562cfc00581910f221dfc80b4a2b806e2e5ca6485cd13121f0c17687a90f2228a421a877f2345262601b8b9705da1fd463a84650856262464391d9125e20441208b3f25be243460d824b130e2b4c8108c42931318741764037931208ac59f4027806e009a012c0370049286601b8a3c852300dc1484a17806e373a366c0370d99284e01b8d34942300dc5eb47c7806e1f1a1fbc03707ed283e01b927693f300dc93a49ef806e304a4f2c03718d116c601b85b093bb00dc53245b7806e16da2dac0370b69276601b8b4293a700dc67549cf806e2e524e4c03717d9270e01b8bf2937300dc59e49b7806e2ca22d7c0370b5d26d601b8cde935b00dc62c49a5806e317a4d1c03719ad265e01b8ce4932700dc6664989806e322c11a947518e925fe30e8c8692f301fc03885428d77048435d4967924a150a4adc55b1e5124f6790824104562ea2492c62323f92476314823d8d0e08f434c49178156056c68c4915998208d41208b128357045c1d784a5037a1aec49f81aa8f6b1a2495d87b5121524362ec93c289c71b5c27148ffa04221aa479c4a30959237601b8c0885af0d4c6a882d505ae3b92440c0350d922b5a3e0c6670f811f2e01b8b6a8d2301eca19466996ca11fc4b246318c622e4c3bf8b988c631e0452b41459ce244f40a58f00827b04f40a281571c3d15c62b88c050f022f8a2b8c77f0f062fa22a9cf77028644f2255cc51188231144208c5486ff00dc1bf4305860a2f82168c48905a10f8601b8c3c87a300dc67742d188d612ac4c1863105a1030e1b2873f0186110ca184327806e2f02182d1610b590bb601b8c8a84af50f496d84491201093e33386892522270c108424d8c9252244db85ca846f00dc6504215806e2bfa0f3c03718cd076e01b8cbe838b01f4705419f858211ec4cb8a01060900de0f3819f042a12940ed803712a636340e292df02462b1c54041e783b6079c2b8824f03b6071411b8b8c83cf093c0ed81c5049a2b320edc1db03ce19a40e2839b1565090e0bf81a883cf079c0e2869113261e644f58215846e093c0e28ba883cf0934121824f07a20e5c0e2869111022d5457493c3084e27ec3c88a210ff24f7446a91a283b723740e2c1c507a2076ca238d8d157d07163e583270486093454592df0ce207149e141db83b623fc4f283d083b70c9c10a88f3288e076c47f88f325be4f0c121855305da0c9ca23821516ce2d8c4c981e7037e095c3cc8b5910a60f8430042ed91e623fc193944705d923fe19388f3288e2afa2a9c8f3064e511c2a948f3849a1f2c34783270932090c4bc8a8a91c301c40e6481fa6ee207c1074063892e018a46ec24311c10bb601b82430bf60f444798b6d16c64f0c1d792df022e4f0c176825712ca2d640de88dd0d7523ce12183d113ca23861278b5291bb24fc16548b5933a172a440c237049e2eaa334d4b507a117763bf85dc8c9f19a43274871884e27ba10fc49b043d16b632b85ac9083195c9e243bd86f20ef2210c7810841206e32c8b388b43195c2d0448388ee120a10ac3970429200e523882e8f7707e44ad47af88c228423d3c98901111e5e0b5897302d91dde3c18ce88e831cfc660469d85560aa475743a1884a0e82205c49f0815104e387946287db258c61c42ed882623720cfc3ed05da0f445408397042a2acc347819e85db0f441cb821507da1a446c682ec8ae3363401b43ed872e08543a08d8d072e08543a084730d1e4b7c9e1869d0242284c2b8819f0d7e0fb4106885901e51af605b86bc8e831f2c3bb8abf288e1d023c5c9171b0d1e260dc8b2a8eef0e5c24c87f3103608549518f188ecf1cec0f6836e81832c0c5d940bf818202fc5c047558bbe0dba3a1ca3b22b60acc7574735a20a39fc1529166858f126c1428a1a82330a1c50d40b7858e04642a680d3016d1af649f816b02da04742d4467b8ece1e9c35c4639836a06cc5cf4251942e1c8a09aca4f026a094452745f9a526518a2edc6392775160e4cd8cc289cf139c5338b1489cf45a45358e82887f011c5b7440195de29a469b9168834f0aac5e840d1834e03421fec9db13910fb634784a103ee))) (q (ReplayFast.packedGroup 6 0x18746698443077e24bc4088987041e1082221c9a3274a199c3438cd913f2345c4d485e30fcd108611a8bb2858b1a1c22982c1058a28bc256441f8262030220bc23507db0fb420b82411621105e098824103350fb609881fd0183066c0608361846a0c9a060c19b0bf6129c0608965039e18e420a87a1046a2c441b0881d006e10d482788eb13c22f0c9b3878120990d863d08415177625aca598bc28183066c10a83ed08564e9424f8a0d01820dc42c980b9046a2e145e1812517660d84a1840c1893e2834215847d006e105c11a849f141a4e945c2841f030e290c94880c1024a02e41b0c3610885107e23e8037093e28345e18781274a107c521842088cb53542a7441f88fa00dc24f8a0d17861e049d2820b083e108606083610f5d107e5e18781274a2e14343866703ea17ec311839f0be217bc5d7854b1b7e2ee439d81a3185e13fc210937f21a20b4c7964417846a2eec4a58bc287db08d4588435b806e064c5b2419b842a105ca598417033617ec1ad8ce916da169c23f435b8856105c810819b278613240de835b274a169c21e8c6307da334a1add3c3035a1a24232902103ee2cec5b28b63083e198433f85630c9216e41ad85fe8ac72d8c33f902116764f0c0d692df01f61a242528ac908ca15141ad85ff0c0a18bc3cc88530eb228dc2ce864f0bea22ca1adc8d110220d6c43244c9882e4f0c0d692df01f61294232842b0d1240840cd85fb12ca1e8423f866916762d8c20f86610cfe18144a288cd11a21514406881110fe167443283150ac511fe9e189c7098e4b7c08b84a50d12199c521884a883f2d8c5b284ff0c462d6220bc19b0bf6129c3e58997004a1eb43fc881d0b4e0f4401b8965086a1e0420b419b894e066c01287ad0ff20f449ee879912d5066e810847f296615a40cd8037083e13222b4cb3b091610ac5b686570efe0d6c4c144c9893a25bc0de85cd0bf61a24810875b0b964aec46484cb03ee199c9d2839b033615dc21e8649006e1e449488753146e1e0c029804510a60fcc4a5811f1e2e45f42b08cd888ff17ec4b2847f0d1240842e681f7094a4b7c9e18ac9075a045c4e38b6d18d6242c33393a50dea194494880370f2205740c987831fa1093e01283d0842b08541278b010c562a7c34484c9115e2b9a264c62b153e093c580824107362a2a20bc7a1234a1dbc8d1424f8c122b9c3158a9f25be4f0c1278adb082e15a4579865b035a1824573862b153e07dc10a84bf11262be4491866110ea4f2446b8afd0f3216fc3f68e04882f1824573824f15b6105c3158a9f278606b42c080370f02132457e87a108ce18b43e444c9842a093c56d8581006e12fc26445818c562a7c30493c325be01dc35692e4849f1824573824f0f0215a2127c62b153e4f0ca648afd0c122b9c21581bd25be01dc25282150d1207dc38e8a8b0cce26ac2ec80371582252c57c86bb15960d6424589630da22bcc39d85991342160412746bb8c562a7c96f93c3042a176456080770d76048457b89e3017203a45798547192a167c3118aec8e3b18241208ae68c1308543fa8609006e1e04213862b153e005c545818f0cbe1c749da8ada8e3b182401b87810c562a7c00b8a8b031e125c10a8dc315060fcc25e847515821aac4bd8af28c1318ac3048a9e8c57085411a862b15cd13e63fa84f88c5751d41158a8a8ad315a401b4609842a2a0c3cc86870fea4b443ac84731b861bbc67881ad23ce0e1c07d8acb06a62b6c558827b1a722c1a2b4c215048208d45458a9f0acf11f42c987c125be25cc9e144c98c3a2be2258c11725bd0ae615c84b10a4a147c8de44b1a3a614ac8d644ab9bce3ed2241d2d3233e2a0a107c1f70d12408425294c9075a4b7c08b8829278606fc30c8ac90cce238c2bb8a29086a083c0c38053008a12ac4fb8b2f0e3a1a9c36b879d0e9910f624e92bb0d124b6ca6481ab0c4d0eb633287f10c110dce445843d122508960c3884084431e84233412383ee0cbc54e8122838b1fcc1bf41a38d4a30aa0a3cc150e7e316a092c9471765032e59b916d16bd02c600384d108b6113c0f6873b060e032a00bc017092e1a3496d81bf159220bc3d480b111c623242bb8027038605b2058c0b10f52085206acec70f8902c624b80170d1a2b2423b8131157a125c00b94c90d1a4b6c0e288e708ee051c06a820d026206fc2418ac9105e1ea40fa8b5b024a206c0d183ad011202c45248d4f083a27220e2c497002e1a3496d814701aa234c1b981c30299051e00b8483026220bc24b868d159215a43d481c506221f1c3a989d716b602640a341c58442005c3d484830ad220bc0e2874f03861f1c3a9881b1ffe078c7584221802e1ea42418569105e07143a781c309921f1c3a981479036039c0a38f32838b04844d689e513de159c4d240b183ea1afc0589416838701140218dc681cf385c0a78eb0802f125c00b81c301ce4f0c45388e481e70edc40f40e78386125c23b80f3058212c407382250442252409181c481e7070c24b847701e612c699c84b10c6e2b22079c0f3009618ac0cb88da8c5718ac079c1c3002e521c4d9867101e518ae0258a09266e4f0a0e1c1c32785189675981dd20d9070e0e192de805300a40f481e51c61070e0e187650f52189208fcec503d2467200bc7a9002e169c3124017a5be005c315811f01b6033c46488b10449) (q (ReplayFast.packedGroup 6 0x1549d2837905e205849cd83c30cc217bc21e84390876088c17a82e5081215fc32385a6887b1c8c2f789a7085a0c0482381d71fad0f0e178804915f6027c9cd81f100aa4e941ba8379020e179467e89810db6189c50e84390792269c4308d450602075c82342f183e201549d2837506f20f0c08382f101ca198c0b28723129e50ec90b93d3130251940978cfd0c4e287421c85170792168426f43c383e20de433085ef0bda177c1e18409087a10e4258c223087510f66a983df90c2145a1e1c5df0bde187433081f100aa0dd41bc80e509da059411e8cf90d2a192450a854d073a0a3421c8517085610b45fa428d893e18f450d894083e301549d2837506f24fe41ef828d03e21c8c34b843d0c3a073c25483c30bda102427b8223087621842b4443d85e203940b2894f04064f4ca32428da74a0f7c9fc805506ea0de431186210a76073c254828d078703944cc8164851b47f445484fb04461a944d3843b13aa2e8a0f8d3f900aa0dd414681f105e313d49438538851b187411e422388f619e2110c3cb071a10e202ac2230442015434481f706f212c421c843b137a127423d838d00a627b41e5854f0dca52cc2ce89750be62e1a111d2df06f24e940af811b0962088402a868903ee0dd409894b327860f7c11186230cc218742f685df0e4618646a9864910c2153c357828d174616e2111d3c307be129434481f70446091c279827f078618842978861138e1d6c72a82f10c921a5c2828d551746134c7f042f18a9e1abc1468ba309a60bc2123c68903ee1aa43538e550a9e37dc4354223894a26f427d88291302091a110c0550d1203941118165022e08843a484ed09d213c42c088290c4d088607286890446059408b8379044210f421c4221a74a4f0c1ef81ad29660394344822302ca045c598940900aa0dd41bc85bd0b2a1f742c38ba304410f7e2f7886884430f0c430878f04420f7a1e1c47b07860f242f6938e84432184269861d09de26f4110818f04822f72110cb23165a2c6c5938b190cfe08822ded3c3094a198c07286890446059408d8b31281201549d2837506f204c442987390f464b0c6aa863d17464aa44a2856b100221842dcc2f117ce063c0cb42f19fae389c7e9872b1f61015634481f705e60b9417880551a06088c0b281170236129448745a78872257421d45a182ca0e745d1443d937a13bc21e422382be4fe4111459d893e1a4a2c3c17328c205922c0c449140515a63528d030bde145c4ea8ba3134d0c0618089a685470a8c4e8898f12d1158e2f688a889cb146c4ad84e4899338a471685271c5d13160ef81e91c89123e8bc918d0ab63c4a23fc925081110861158b4087ab28044e04325938609044db42e3882e338a0f8c0e5166205944a781f08547274415185290a363a92151ce990a4646a200fc6f92116007a145d3d309ea485c50241f38c764c320f8c66313fa27c431f93d4837311c4107865b0f7e1f1c1f088ed057a0314496897105c5065e5a9841f16cd042630e8cb6818704240618233042a08d4115819708e60e1c8778965036206e43e58b6716562cec342827b115e126454192151a0a18540658753206506e61158109046a030c0cb81b928ea274a0dcc81d0456042411a80c3032e0e1c4b281b10466085423990ef03e218dc339866707a223740f38997083209ec0dc8dc703e60eec3bf84991a0a1fac30a903483e7028c1bc87530f8e516a0dcc66711ba19cc1e8864b017203843e381b907c107c610792630e4e02e4a0d8025049e23740f389970f8e0f8432d81b9857a0d54607419796a6076c65d86672835042606182350456083c0848b5303b632ec40e87c1196e061c3f88235046608540ed822b16a64e946128cc1286224a446181db0c4217746524109818608cc10a822b0fea0402082cb650efe2db2080c9d30d16040421787ab1bd62362080c02509322374216868b0f9620744cb824f0efe083c32d87bf13ba11cc0f8821712ca123c0d881b90972065c231867b0f8e0f843a987c508de1e2c491892b125e1e643cf879b10861ae43ac89b50a8e1a0c443821b0b7216f407d8109020a0404a218e148203123c0f88217068e0aec44481f307aa0404819913322364e149a0419791ba009423981e7051609ec19280e11b8e065c1dd83b7206a131455682a2864b1f1c1f0875306aa44020dcc8dd09320094a4a8a7f03ce0a2c3e3875314e9030e1198215046a08ac10780c303720bb63e5881d13cd06e63fa868103e22d4c0ed881d274a32dc61285bb0caa06e43df94310ebe248a0dcc1db0fe23302061c1b30466085411a822b041e11fc21081b9049e0c946608b53090a161c3bd8cb305da030a192c24f08fe1084239838721de2594a3a832488ff20743e585d716a510864cb8cb728ea2d920dcc20f0cb61efc3408235045607c40dc8b5303b61f040c38cb30a8e1dfc54441b9846608541158473070e43bc4b2832528ea23740dc81e6864b1e2459d420f841e32b44d18253150633643cc84211b8606b4192803721ae334430a866119aa334c33f85a10887288c9154325841e32b44d184210dde03ec6e181ad15061e643438a0f25a21d6424c84731bce0e1c67884bd18020d4c64c8c5b081a0c92210c9a3041e32b4a3a8eea841f083c1dfc24b0429083e1208131094e268c5af93a5186203042158cd50c42) (ReplayFast.packedGroup 6 0x8541768327092e237420c80170f9607bc239824f004a52541d584bb03ce0a249e1815d0396123413d868f1df2398c0dc8ac903fe02447df899302f6131c95486130595038624c868b293a1fac3ac879911be0c8a031c027046e06b40d881b5064e018c4e940cd8f96093c013823701c23504240820d044a265a013c02706360852013c1c1004a0d8424980cd0756040419381f7004e0e3423980ff27864b7c34781bd10da23243ad86a70e6e33ec2f0878c804f040419394c903820d8426580270f96124c1d583e1049e00dc3c0818f0d564f0c96f8051041e06f446482cb0c510406013822b0f95009e0e08361092611dc7b584bd0202009a1b0c1db06c2076ca64841713a50c6e11f824b26961f2c00b81da85db08ac06194470f9507160e2821484f336b418d425f884e00da0e0c40d05da076c217803711ba070400b87cb04be08fc10a425f802e1f2c0c78469049e1e0491c93c3125206b441b8873101607ac3de82b10749070617681db11ba10bc01b849f081a0c9c9a5821502c6093c01381e708d61e04248822b0f96511c93c8a0f0cb60f7444983bd01c21c9c6a0892312520aec22b8dc70c6e265c42f88731016061ca0e894b10e20e943cc89d304be0aac0e0827885db0efc1b093c3004a129c1f989ea820307f400b8023064e0bb408043dd91ba0f84509835512ad0e8622b8c2c87331dfc3d08add091a222c1ee891286db1fd4153c49506ee058c255426f809e05b20e4c1dd1c61058e1bb80cd092a287c81081631bd651d43fa87ab264e1a1c05189fd07e20fcc3a981c916f61154115907b03662c9a0e4d3270fea0a9c7a381350a8208f20e1c7810eed03361bb80cd014603340b190e106ee37ac1f888dd054e3d1ca148134819b058c3d58d8d049e00946f583770fba070c1f884b50d660d2c137811d0f96511c2ab87c7006e274c066899683870ddc24a8d8d1ed609bc3e54163950600940b183d0838311dc01283ef038207242bb85e9041a1e445089337038625da153c4010eda09761538b57052609720b1cd8d02c609be115832682c72a0c0b1421b84de4ddc58442138952027a0b1c1630f8610346f587cb006e118ca2383990f0211ac50983e10f8e1d4c10792ef21da196c49587910f9a21746d7844528dd058e1bb849b1ed6028c0b187f50f95058e1bb949508f2028c0b187f507a1058e1b6837702c6525422690d501f6126c2258405035a084c22f80a3121237ac3fa83270f0248e44918929108621cc10d84410741086e10d867725810e8646e8a1307410db66f5803682c70ddc0b180a285af0b5c61a416386ee126c7b58deb292a112c23a8403080a0d1448d87f502c623746c6836d091609842118fb1031e1f2a245c9cf045626e222ac20f17a21cfc605445189361142229c55b219a50fc2db443d83c607747d543d59c6e075c72543c5a27a07947e6435b806e063c1ad43c384962882153c2a722110d3e24582bd069e261a1e0cf0503fe3f2a165c09705950eae02a924a86f3225c0b987ee86eb43fc7e78f0904f607fc4ec4325a32a462c2ae8f1085e341d476081d9201d08e63a4823885cb0b94890829721950b9615882a52111091e399857e847313a49ba41bb80b6162c7a9810c835718f4201410d8a4616ca02ac05506f204340afc36103b5043696f811700aa009c23d815d02360eac0fb84a507aa0dd41bc83250396057436680f91302161c40484cc80ab0de41ba93a500aa04343ac893d0d124b7c25281cb2786214c08b92c302be188c0dd827f0c4223ac0d5824682bf0bc439182a2821b01549d2837506f204344c088090472057c96f893c857318c411a8a2084730de49d282f1021a0dd44c0880900aa08e40e58619054508e61bc893c821b043402a93a506f208e417882e50396186415c42e585e2269c1808091237a3af48ee83c10a36503c1e28a1d0872465a11cc10d00aa4e941bc893d0377072c9e188532586150a086c68700aa4e941bc810d0e4609fc2298455094a169c4d3842d22f6463c2a08238821b1b7402a93a506f204341e1917b127a10e467993c2821b1c8c1ba82cd037602242a0851902620b94759912900be04320ddc7230c4614649d2837506f224f496f81cb2786214c6cd941903750f7e4c0880882bf057c2a1870b0c42518a1e0c5270a360f021e1c1e503be07a47f4905b07863a721e2c1e503be0f146e090091b063fd21e2d0731b06418a1e1c17b008a370431181a487831c8c8e94239902608e428c85290a3622447544239902601549d2837506f20bc431181bb109201f495a85428377204c09881bb03c607a47ed911502f6069400580dd04d63c54859855b047106ee40982cd1cd63a3c0f28e3302f6069400580dd04d6386472d855b03750bc65ac824119490b96172882b0c490b9675981e9231d07c629b940e80ab4e941bc81f105e2188c29e80550016059621d83de80ab0bc429e862303e201549d2837905ca52cc34381650a2e0b6621689a682cb014c1b58d730ee6059416c836f02fa1b949398b87078203942c08e2082cb11ec1ba877319fa00840be812f078a0bcc0b242e585e214f43118055274a0dd41bc82e506d61dcc67e8021025e0594173c2e70b4d0b961bc82f10872188c1ba82e50dca52cc343875b0f190b961788379087214f40f88cf904460b942d342f183e2))))) (q (q (q (ReplayFast.packedGroup 6 0x4140628253187d03160828225004e03140a34209885a1c8c1f680911d1503163fa80c4820b08941078147004e0d4c3e18209057a1cfc23794311256217425d82e101721d8c3fa90d7047a19840824209804e1fd4013805517a22a0c24c947521ae1e6459b866118721dfc452840d084a12f42398036818b083c12992d328ea435c605875916da192c33080c508da0b7c104883b107a217c42e832305ba328c1308377870e00da16fc25319d251d40c88b6c847b196c39f82bd0e522fe416f89230172031442f88750ec62cac1308a8325a600dc3cc8759070e21bc4b241cb974611520a3c0270fea009c1bb9475028e24ec3068b8a828f0ddc276805509ca009c4bd81470f861d4c9698a8317b62e2c11e86ef115a072c0b983df12ce042a276c02706ee51d430644e5804e0ddc272864118d513960138253004e01544bd875289bf19fc54444db920e3b842bf44d78d3640640999270899306442d644bb88da528a25ac8492026226c13c44b38d6e21b212dc70904b5129e30e8570892b0fb460344918d0e009a245cbf507170e2c10a4489a2aa448414990ca890344648a68293217d024e28c809288f3146438d44778a3216c223ac5190b6d11c628c85b488d71464a3e44698a3223a2231c5190a0d118628c932288bf146428044538a3216ba078c52b01e1022e04580f0888b16ac07844418b3e03c221ec52901e110a629380f088471494078441b8a4603c220cc52101e1105628f80f088231474078440f8a3603c2202c52d01e10fb638c80f085974a4c16540018a42000207cc42f01f10f5621e83d48377148c0dd430980aa0c220d5c49f03550f860ce87b4840b148410243dd8a4e114a086c13f02190f6e01a842887a3185c3ba43bf8db614fa16fc46f05bd0b2605982c8840b0a6410243bd8cce4a44022892087070dfc683437d86fa01541c1413b877a3e4409d8eae877b055498f43a994be1922047c08f01e105263318026827b04f42a94145828a0524555438b86ce0e2a1d2c0891d120aa489e439983ea07dc967438b86ba3132109c07104250e260388a79257a07321c0c87906950dfe009801b013d0096a59802486eb02cc0b44373a98e4a521b0c7130e0e09e21aac72304f10d1e010801b025d0cae01287f701450c9e5d481b319750b8e1718cb68643301c20b8bf4863715744f942f783c63f320e1c0f10386437449942ed8cca009a165d25728c60d1a0a0c4ff01e100062d78a19117600040a042c38a7e13ec071816c85773f740f18e9085471e4426985711fb905260ab81491e1d024604880f08513123c78685591e1d09e62a182a301e1093e26b80f0846f1814319860282eb16ec0ba40f181e232944c982370fea08f211bc9930ba2125c346898b1b8908964bd8026842f094c013420d8fea009a0f3d475004d076ea598026838b1874013419b87061a8c1c240f181e2129c0e289af0ba224dc0fe824b0335071607885d125be009c2538937121a49042b3842b0736532430e84350f221e1c1c2914481e3174496f80270d1203c41208b590ace0e6c4868c7d199e314c0e28c29299218741ab8c97081e331a0e2c21707da332a0e1c4c903863f942968fe6838714ac2948ffc83832e941158b4e83733d3c821904707ee4112091c123065e208c4e341a1883a1dfc1b987b8831f1a24457418d8c3a13d20afc14d0429057603e8c11112e3684a2c411589465052080c14d0972353a07cc38d09260452070c47305ed03360e18036802b005430f40b5a78601dc96f4063816a1172013c0cd004e0f4412781c4804f0384013823700c60c9c0668411097e265c18d822b042a1f2ca2384770cda084410781870fa9018e06680f906fe018c10a879307c103e607080cd002e1f2c0c78027046e10441c487f314a20f42031c0cd002e1f2c0f78027046e0384208837f27ba08543cc824f00c636343df84b303cd033606681e7063608546c6815e819b03e4013823703b60384208831b042a090406640f983b6009c11b80e107c210444c3888d10be223c0ed8027046e03841f08357046a0c9c252868f08c212242088389072e03e4412936e81f30c4448f875901f210d43fc8025070236c413c40e1804e08dc01b831b042a093c07081db082a090411a87cb064e008c471820f1b1a136c0f3896307c103860138237006e0c6c10a82ed064e237420c80631b1a079c080879327ba21ac1f080e1189d04060138237006e0c6c10a82ed064e125c46e8d8d03ce09ec24692df022e03ec3478ac90202106412780170f96197c23881ef136a07dc03184730f7e277425c815d03421d3c48789d305760e643d0867f132e24d41ed88a5083621dc43d887d07161dec3be87191156484443188cf10720b0c476832106561814107873d056e1ff42c8858903d622540ff818d28fa15920d0c101097205740138237006e0c6c10a82ed064e23746c681e704f6247c20c80170f96093c0d08097008e012402187231326186450b908d2232296c4aa83751dfa0b4c27241a182ba009c11b803706360854176832711ba36340f3827b123e005c3e581a103c607fc7308e0f06aa03741f041a1804e08dc13d8fbd1c460d5415483e104d63eb20aec027006e0c6c10a82ed064e363448f810111ba11cc12783b707760ea4263843f034225dc3bf89968203009c11b80370636) (ReplayFast.packedGroup 6 0x15cc48c446d80aa05b2222c29d00be3d04350441f80660aa40494415882a107c8e8840f23b5107e2148411239110568dd91ab083246d21cfc445041d0d3e1a791b486af38e40eb8e2486a71a9433a434fa39210547584331a0d60774758419d804e105c062819c864b0d6c066901085a30b44207841b1d350b468d5843d1d4d0b0e240840f091108860ad8f8881ab1b6c16140c581aa51d40628cba81ab51d4a5986670e4e36342b38cbb1876097c6768c65006e0d5c1a782d112c61cec32684bb041d031611a8bbe80ab035402a80c5197608d402a80d509162efa0e0c1c1033b08d41208b0c82ef09040cb4161844210ea08fca8f023d01560bb8055091603140b08187804624f20b0c0270c42031402a861d09160584a5a8791019a0c940ce846d01223a4202ac05502ef10b40c3405580aa05840fa80c506a611f421c8a1d02ee0cc41be435380aa0c96062843a851347142ae91b8849f38bc20c8e2a82c3122c062893c80ab009c30e862100aa23f43e98d8917a64a1c107832502c23a245e2842306a505862028e130aba3a3204dc09b083e10f42148e8a813745d474480f123150156013861d0c42122c062805501360e7c0b0824f041d026e04d820f02c2122c0628055049f0a2449e925d0ea5026e24580c5041e24f426f8ba9196e030c12784c701363a140ee904089bf122c2208235177111b65fa823516f5107e742840522ed0e7e744917503ba105482283538c264602182d069087a415a0cec02702c20dfc1de41998cce1bd20c3c42b081a0354062837d1f8621845f8849b071a1eac5188a1c81ab03542fd80c5032e08ac18280d5048203142fd819681ab009ca5984f1084e107c11a81b30d02061c013866703ea17ec062805519821e044a58467196e1e84343864d0c46127c06a80e314860e7c4108199033a17bc65984df0a9a00ac1a9814100e2419206ac0c519821e04213846d041e196c97a80d489e3061c01b441f83fa107c182c0c509162ea20c3c0272966122c013881d09e22eec3e08187082e122c062805516fe0c1466044f189e2009c3e08187103a031411a81db198213f43bf85ad0cae2aba27ec0c5196d13c601380230916015427894b3024913c60138023046a52cc23644efa586495c20143538afa49c40d189c50a964dfc1a98230847b08f48e58eb5082a46da276d1db087a3aea272c42901e23ac226fd08b25121fba263c79100aa1d4c062846d1442131a00fc01f004d132e1078ce10e7e30da031c0630c91131e8e08ec5087a479225ec0891b2e010474b423d847a46bc20d8e9e847b10f411e41ef8a8e1efc32e81ef03221dfc35584df184512ee2388689093a132c96d8627037a193a247c8a7138e03da245c0c51b1a0df218dc20f0513123c18d828888e31a2424e92bb25b606f4300446f80a6131a236c0c500aa10ce2198c24839307240f181d71c8907260e48fa888671d041074425977608ac11a8b4c8233046409743dfa50e1f4c0b643af818a216211bc141046d0b463c082d086cb462c8ba841123010d8e1d787d900a10d7e4cc816a86a71b5c13c43238a6e14d45d1430f8892508a170c5890b163e1a160c15707b50af637b858902550a8e24d82c116ed096e00582a2840f009c1008207049608fc1198b530d46096a149c0c71ab9096e5d4836716f5094e1498570845b3d641f6822d165508f6755840f1d69081e098835f09150806100836706c63092100cbd106ca2fd2095c12b08c1053e310802682574c1c238405b829e393c19180270c420224129909d02563d5409f805b0522426429790970d9200d492b8e4f0646094c84e9083118a1bcc049935b08f104ae0958201213104ae129909d029e04ac462817306a6143c8b790a11c9e0c8c04480610b12118415e88a28403053c129812b118a0c8c0a3c0270c42495a095c14f1c9e0c8c01386210256420c0a3909926d608f20a3c2011dc604ac841814f1c9e0c8c01386230112094c84e84fd00c209e42ba909f0d8a10cc0a342018256420c0a78e4f01120c8c129909d02960f7484b852f213208040a3c173214104ae0a78e4f01120c8c129909d0de6017c0958ee3029600bc1038093212e20649c9852f117a23d484c847508f208042ae86c71b2a428484f90a3214a1cb412d412b829e393c02f8253213a1bcc19180890256426429790970d9200d423c88f527260b82095c0ab029e094c727909d0de60d4c19180270c4613f413c8575213e1b1423c88ef025a0c3c3ae8311079e10e40a3812b025201dc6e1414f84a6427419180270c42001429e90970112266c77183dd1336053c77143538646009c310808904a642741ef853d0a6e001484b909906a602ec4cd81731dc642842ad838686a7094c84e832307be14dc84c86f10a7a425c0138621000a02244cd835287bf42540f48e4e877f162450c43878b1200021a9c2071dc50d4609882908647094c84e83511c9e108c84c832306a20774727435184a6427404484290832425c84c939b01d61fec85143239122406a129c25321320b7c7278541004e02242079097077e012430e835100090b7e16f808885c3055404942df810a05540a3821485bb4c1c23b42bd917a02342384261801e50ea129cd831c9e4e1c11ec1dd2035051e727816b02da078c0ee8faf12e6406a082d40f144e05aa062c055004e)) (q (ReplayFast.packedGroup 6 0x5dc02845998e7607b400886272972183a2c9c38911922382167d439059e01140dec49d037a1daa067c021019e0ef22c8d14b229a10648a445738ae63ff22b4c41920ad14b67208e3d0852390a032c055011209e40b4806500862bea124d1530822452a00cc72307c2092400c83ad014214b2032d1b3238e456c89280651f2114b613c8d8917a64b6467c85df0022150a124c01907c20eb42b4872304f20dd41248805038a14b45ec858f88ca163a124c3750e7607b41f082490a5b14b42c3437580aa144c1ba94b88b1f076c3a94587a7861606106893c8a5b1194a588752803314b400c937f03b6138200cc3ad07c215fc0e28581003201d4a5c85f703ea33f467c458187c20eb494a86af09c20ffc3dd83c313624b3a2bfc1f728ce4b6c03d8a270942174c2fb457b819a0d6c80045798c86221445a45739fde10447f2456984ae4b622b3c125046a10ca18fd12d1f2e0c7c8f840fd81fa08522b2c20d014508b6116821482b33e440ac8f7e88f34a7447884788aaf1ffc42882828aa711d42a3d43f0ef115160a481fb247d150ea5c86488a7f0154a12453980aa0e12296c055073e19d2059cb870dcd009e059802688e311c4013452ba4de009a062c0c5004d06660cc80268a534a8401344d789ae009a253c4a7004d0ef61de802687130e240134527a032009a0c6c18d004d0db61b68026831f063c013447f88fe009a292d41b004d13e627c802683e707cc01342398472009a162c2c5004d120e24180268a471f04013452192ce009a28fc8ff004d147647980268a3722bc0134519944a009a28bc7db004d143e4f080268a0f2a0c01345059222009a27fc8f9004d13f6598802689e327f401344dfa64e009a264d079004d12fe6e18026895b1f5c013448d8a0a009a244c641004d121686b802688df164c0134467a3ce009a232d3a5004d112e948802688874d140134227844e009a218d2d3004d100e938802688031a1401343e18d2a009a1ecc661004d0f46344802687871fdc01343c18d32009a1d6c697004d0ea63338026873f009427042818e7607b409a8401008e4e2c1c6806883e301540f8869102d5045608a8026848f009c38686630502091c11843798ef24c3c20f43638b121bdc0cd431d8eaa4f4a18ac571232109ee73a8e61046f01b437f828283df009c331870117f6481c3b441a180aa15040b64051804e01549e180b525be076c0848cb3038e06f408b8cc111920144311893f02da32dc06f85770af2083c0f78b5280a3009c08493c3038e32ec65992df037a232405a8051094a1a243918141034206b612b8278834301540238bf506f20fb42444109804e324c6c68c4d091a4f0c0d681db198208dc13d88530f3206840844237804e32cc65d867f06c64b7c08b80fb278606b405a84a51b1a324c626848d0d1207dc02a83a910a61e6462789c70a1207440d0841d030632dc23386610c460e7c01b9233028208dc0cc854f11a22d4c43f88a5063a1dec18a8d2107810ea6013875925be045c05a93c30d1207dc4e3850903a20ea40c18b530cce290c232866e84f7009c6c684a50d1207dc6498759075a330430e802725be4f0c07d81ad016a3634626848d196e12fc01b819916a6470c491885f10ea09ec5fa43ad875a009a1d4d3c3016a324c65d81d1196619fc96f80fb278606b425287a1073e32dc22184c8873f009c33f86890cc2188c9198141046e15144af4243804e25cc0bd86210711040e324810304850e6e01386850e221c4c30d4381a75e009a1acd05520be104483442958c46009a12cc4ad004d08be117805b052a3402117c22f0566096214ac295055a39821a7c05502d50c6e05d8329162d09ee13d87e107b10b760718d8a859316242c5914302e63dda15dd0f9052e39ca137cd5d04af0154024826e847b01545e542118022003c02189e2837f077c744419b85ba1182059c0b3015649c2090c05501c61d5c186411f873e0852074c2010429036602a838080c7018c1d440d79e0244f409c8f7680e3009c06c867100e2084434f859301ae18d2038c0d9024201c43448671002e11242268227090a11f456492db033603a42cc820b129a34940df866f0ada047c21882cb04f23f0c3918d0d0c46033415d41cb840e08520cdc47d01b251cc224868925b605ec1f08ac9090a089c226812100e2482c338801709fe2084a64823c82430154071837113f6290c0b684490eae011448540d9804e159c06c411f802e066a06dc0291d1a25cc0ee904881b3047c6c684df004e199c40f8689002e4f0c1cd92df094a1d4c21d811706f2048406d899b12e625342d2802901b2072a090c01710c20e6c3a9929108de0c6a08fc4df004e199c40f8689002e01c412b839b25be12941c28753087621844808379069e082c16b811f06b213f208fc017041e199c96f89010416112c1cd8753016a129412b868903ea0484164866f0c92163c1f0879107a2100c08f83c315690d3e3a9838509e200a41008c1c85a30b441a742578cce1a2412b45018876026a1f0d2af0bce0f8227fc57d0af6152c3db89a104f20e142fc423d8862074430e86210c2628a411e8d4f15a101c627f807116f22aec94844ff8d1250f496d806f08922af227ecd0108aa4502278c4f103d2079471244f19ce2078c7e344df9106009a263c9cd04f112ee9d684608917) (q (ReplayFast.packedGroup 6 0x714082829506a9086e0b8829500861c8c14a8055038a04140d64171852a140400c8055038a11b40b4820b00de011c12b805704360b4411082a1020a05c2150c0190912083c22084ca84430a5411082a085a3095c280801900aa041420a42a19dda10a4773421b852a1c8a0b8c05504ae11b4280801902d201bc02b821102e2086c16982a0843701540b8821b05aa0a861078b3708820904610429388723f0c0ce426f8b220986207842922a9094e15582c284373c8c2078f2a82e3086c0b882218aba083a10dcf03081e3c12105c055074506760ce840f0852460a0f5d0a9227245f4129910a83b3095ca1d419da2ee10648b9419780aa15920cac3a9078105f6004872282e3455c207914e80530154098914522fa46448cc918507ba0fdc1108f16801300dc2138295029e022c042810b091203343c8853d012a0024014843702e2083c0ca846500160d6c0be4195841e124c0668791006e01542618193041a49e4005817d8af615647f5417182c6124c0a4857d1ece149c9038a550b5213c426d864707262cd2014c055026245f48c880290ab242d41078f670435042e43082e302e2067408586570caa1964660820f296a065a0b8c0710b3d042e01b82e30326067465d832703d620d469140a780660222045c009029e0a5402a846d02d605c4045800b0096082c28483a9018a1194071881f052a002c03882ef0a2e033422a8125036640f4154902a811705c423680b90012053c14a8131006e042c1ad818d011616fc1ed80a681170aa4012879102fa0334681808a831b2cac6018195180d029e02a81311f9214bc29d8d03014e3f3c395805a82e300240a78295031a042c1ad81710f22033471a418d80aa05ac2368009029e0a54005804b04161424062846501c601c41778517019a04940d98e4882ff16ac744417d86b61e442bd80cd05823faa0b8c4890a85047e0ee81e31f45042e09881fd018a1324a5884651486030421940a783c63f2a019c0331b96211c20f408b83c63eea02fc1e303d23f52014c5590aa50026045814f00aa00a4236816b009614240048ec903ba41ea004c029052a282c005808b08da15dc0be817f0416038c1d4800907c2083402f8435093e018a02fc08b04be029a014c08b08da017c045843b0051017e045814f052a0154106805f0392036e153835e814f015423680db02d5022e01282950a8214f405385370f22033404540a782b61e4406680a681cf226445e8474814f04c48f291f323820f7479f408b80aa47948b591d723e60fdc7cd405f89121e4427f80170649007603082bc8007017c00e841b00060b4401c93b103c63ffa02fc01d0072000c16893b103c63fca00ec03900060b44004801d00be1404137405f87c209bc23682570bbe501c9f1401d80060b4401c8ea71d624ec4004805f014e3b241f094811d8616240458e311c2e112c00e40a780be3b24001803905a200241f080e70117013c149405f823e3ac201cc00300723a9c75884191d7500e601c84050836474201cd1db0846472200ec1ff150d000e391800309ca13b2001c18d00720cc49cf83730ba244b412a805f003a0a74045810b0542459408389f51b7a07148038f3b26fe1614513908b25121bac8388f97063e000c1eb8171014e155a00ed39f225a002444886f920e2000c00e8851253a09842008607038a0764a038107200e3cec8718721005e1b0c3528267252a0e5c5054261912241c413085ef03b2401a2e8c3730b9b367c94c800f038a35721b9c0390e4646ea0c6c039031a46ec7b185c2831b232c0c6800f252a1a940e284f2866300e474d932d1d7500e61988e9b0b9a184c2e985cd038a041c72c86cb0c26391430880030c0e100438a8009280e385c9cf80391cd2042c00e8851253a099c1cb87b11d8a4efc1b945cd84c217b42e88ec4866310142e6833104c217bc7ff81d9112241aa198c4050c260cc22e9cd890391174637c8b5084c34a5c9bf86a504c1173620291b48b8741640ee8e9a8b7f01547e6424980aa02441278049008e16f47fe8089055609222dec5bd083210a47f145bd9fe2103c7f3424f849e38b22ddc3e10a01149629286268b7301542dbc24922b516d621184191c5916ce8ea84051d5916c621d8a1b087116be0fc85c3280d16b61ec8149250d166630581830711109648a877f0849159e6c6893c8a87167c49e45158ace116e232893c860f07d4227845b00620c1c6bf4501852a071448e41c1a0ba103c8374141838205044cf44b1818a0702178c08514c6101417843ff90c21402177c5f10fa21e44005885b05da50d40fa83e129a2153c08140cb824a08ac06540f58b86189a02bc055002620fa00cc73b075a0f8400c805725b203d41cf872303da145413c83750387192430781830b2503d600c889100ae00647d292d906a9015e10680190b32015c1cf87230a2a06b202bc5990032015c44f889106a9015e2cc800f00320f841d6872301ea015c17782790136184c0f281c285df0eb41f0839900222f4c2ef854281eb52c451c875280af0e6400992cf01ea015c007801308fe09e428a861317fa0ffc1f2849d05fd015e02b8bd30dc217b42ef81c50c92271c39784b10ea103d6a0580f505de09e43098bfd09b210ea2d5c1e51c5916867fe81e52315166600c83ad0b32071425480a1038a010c022844b0b3f) (ReplayFast.packedGroup 6 0x3f413242f582920bd2193c1490e0a14c436e823105eb152c9038133080509c611280910a6e14bc0a79257162e01541c2809b85ea0bcc2be409186b20244193872304e24e7c04d432780ea3bc204dc3270df222442038fc301350c9e448809108760e9c21c939f0df2102a048c723273e09bc37c889106b20dcc05088c108720c9c1f680911cae219c1be88c486e7181c4488401273e015405d8439087653242a2806502330f3403d811886b31be42834327893616c2138d32d064e4e7c0a4827106b215b4236436589720f02138c37306ca4e7c193814917460e0c25c80310df20f8421c83590afe09c42b6846f259d0e0e0a480450a490dce193939f06aa0d96022810686b30c9c0228627020e04dc2fb432780ea0c9a1aac985042902c60fc80070b5202c2198c4c90d8210ea193c53329210abe1938d8100b60ab41578e78864f0c9c728805b056e42ba193c3271d160aac73843278552343a192c14f02e10c7e1e88dec860f12441e040c5818a26ba182c5c50b82189a07ac5c701e90c0602a821485ff05cc0b54223a21a44ec14e8e868423088c0a781c50421088e17782230a7609ba177c575052a502a111c04505fe0154027862705de1b94274822312e605aa111c1cf0a46088c07b8d7f25550bfe02a804f03ee0f440b580ab00ee25cc46481990306501c07b856317fd0bbe0e783af0952015414a84fb01c60bbc1f0835f0d7a07e40c1940685df015427389a680ff011402a816d0c4e12a403f82ef0a4101fe0e7838d0952015403f899103324d7401082ef01ee0094175801507d60f1c5c3927c85df0394139421184224a1a13bc14f001212a417f827685a316242cb8f8484b3123412c84391ae908d62b884d320163f447a4900107ee3fda115c22b041e0bbc10a823f05a2005c5b1422b841e0bbc1808a9b04562a1c0f3823515c10c061198bb885df168c10a41c782be075c0e342e5a39e475421491b085c7093c0eb821a8563231443382b11ca6106472b42b188360b920f6c69d1cee0ac48ad41c783da071a16acea1080a46fa168c215049632ca161c1df013506c631c8c9f03622efa145d06f085241d2127c3590516093c82941c7838e38fa0f6c1ed20c2101482f416780aa059a0dec49d037a4b6a149c5cb280d07060e09066851710a4207906084d3125c0e7424f8ad20d62104c6d7041108b602283e1075a053c67e8cf9154108261cf871e831b1de49308268824f063401b407980f2049a0b8c1710412460420291828413108c20d918a838f390c20c8e4082bf093c0af8ff108363ff20bfc05f02fd057e12785b5080a3fba018c0310922094c104804504de182c0e384f9027628b42a284f48277013c029844b259d00c610493f904de184c0ce826f0c161004018825304124fe402283ad02be13d42a285a5124e0a2c91d822d02750a2e129821482bf09bc309803104a608249fc828b087212e40af428b80a6085414581e51a9d0a2e047824e84df011431342138fda4b7a018c253041201142d6804f250e24e42b6943b0d523954018821303ee073a018c0452876041c30781f708b207d4227836b00620a2c1e5807d086e2304253822d1bf1094e10493f9008a11b4110c04f28761aa472a928700aa05ac03b803104271244a0342118ada0154200816b00ee122a104c2090422015402293911b82011c1098d8d00e222440d3821b03ca050441582210492134c23984668493092452d4213a722084402a8043008a084c30981a704de370410d837f155a4e440238043077a094a137c01100aa0db41864253934e094c52d950b04f9094e0f2814107de092612982c30852106485d4221808a1f7c21c421b8b7a15ca108d2cd0413224413c41058a5a0c14078840520a9011608280450429041614a80450142071404782330496041410480710a1e20745b98bab087621845c683ed0f023a2c3928e9084130e64125823f011e4b3c58e8207094a02d49e183ed01421c8c1048e7908760f94a1241ed8836108c834419d83da16cc0ce841b1d8107b68f091cf08463ae20cec4190b6505c67448e8708323a2a0a0c19d06c9043e8d88419237d015e21c8fc305260d92022c057052a01540228169038a038c02a816902d6010c1bf8389151a24f4082c20d0a01011602b804503f2191c0f6810f0e762f3c327805180ee33e2022c501041a05c402b8295020a0714391821b08da082c0378045042205dc5fa87230492075c028830102820734830421b8b76056c0638278834f015413785b882e3041414a80570b76004c1bf820b0b5e0d52082c29500aa02be0e2810480af01540e28295020a015a032c05502d605a403a942680af05c414a8501003207141ec80af0e4616e420a827906fe015c105809f2722056c0398a8d06b2069c8d991c71f2244940328e09103a119440f808880cb0a5439180af02e209e428080190b72015c9c8835903be07141bf8a8d034e462c0eb8ffd0416056c04f8d7f059a01941db8382834f12540d98f5880af0154007805700860114023821101121e9c59b81a71ad502be02a82950a02006412b820b08120f642dd85df015d05c614a8501003216ec02a83d902e2086c2ef840904ae02be27b86a7060e02bc324421b8a02083414a821b04421c8c04f807506fe4e4454682a1103a24f2150c43b10c20672110c29500aa)))) (q (q (ReplayFast.packedGroup 6 0x44f2040c0811d0e088c15b82a92306074c855409980220a5404c858d101214ec0048dbf0db21b744c08d7518ae25b41178cfd068a305a04cc011005609e41578b1709d21a6c0728246810304c40408091014202641928cdd082e32ca050c29b057a021c0368e628133074c95b83a500b20af2048ce8f056e0aa414e91972166074c88a408181023a3c8c782b7053a0b848cb8d0b222902062c482d11d120a6c15b8d0b2315009e7e180810396004401585511ce244ec89e80610122009c8a14091a27a00ac89d80111ce215440a780910a761ad489c86c30dba23ac01a8469045e451c44a82c90df6203c00640919ce2018489e8b17227e0b2450c40819f860044015838b1ce244ec89e8049228626049d98809162d01260308551004f162437b808d033500460138049014233dc0088a91029e0e24a334049804e0f44008802b029201240a78097010200841ca889b2786024424284388123053c04b808103020f44167853d0a82015405d8091133603941138c790311024602a81f702d215f410e80688103164c5464049808a01c41bf872317b200c4546804905c5015e02a80e3019e0c32013c149060e015c03983e1008a33dc2e588e100222a44137853d285200ac0a48551042a03f40488ed100863b6c0db808113025354242828d004d0246106837c810315440ac808106ba0a7c6308e111ed902067c08f791efa0e1c7bd4073844a0044022803c80af053c1128011008a028401ec1211279004600880550142053c02b88271336004402a80a1198a13ac201806f28820a542c18d49065e0ce402b84a100e207dc01e831f1a9607cc429805507f24fac22e83c9096e0be4525848680af089400880570a72015407692ce80af004402a804519ee0ef4967403d8022052401e849106c900f60088055014214f401e86470102149a01ec43b08720e3424d92270a71004601e822500220124a148057013e082c04880731bae02ea048c04906fe027c1058afb10f201149df80e3061e2f64083816080f3038c49e40578a7a0042023c01109d21ad201ec0110092028476d8cc509d21ad41a540118292121402b8047005650a40a781490aa2004452a857d0086266c55d88271db60d2c4bc8027028e1142013c4391f86009c89f913922763ddc89e858b0001009e4d782070dfa06e2008c057008e00aca148311002201e404c899b00de009c0488d490942067c05d8439079e00f422683b506921544074805b02ce1de444a812d016e0a6488281350fba1ec488340b78316455201ec02b2852011c0088057013201bc6a480bb08720f3c52d899b0806009c03c8091033e510401e83110aa205842e7898d067e1bac074820100b61de444a8899025a22f422980b705320a0c0369154816f43ec2c49102813350a4008807900ae011418780b70872126c1c680d7013210fc36f878d0f9e0a0206bc0472852004405b8439069601e40a48979058e1f743f283c0816f00441a5942901761b8c35a407988760c6a008c057008a01cc55d84030c7e004403c843b10c2128c05b844d069a2edc1a087490e8e03a48a280d715a102de02b807328822af405b92ce80f301cca208d4900f20f2433e86df176e0e445e340799db6276c21c849b07de08a4967401180ae01cc55d84030c7e3b6c00894411a9201e419d80b701b210e4143831681b30f24503898c816f011421d886100e208541ad82071f8d015ea148057016e038c1b88023296a36fc2328169109e06240d18902816f08942b34057808e025405880b7127e363404b849b02c60e4c02b80691b7e24f202bc1632852036405d843b0046015a0c5c23721fd059e132848081b30364071805681b30a1c05b80470afa100c4c68163012a025c0a78045010a042c360805782c6159a023c02b285202841bf825304de100402389bb00e616a49ed857d0806190c30d839b27722634522827d0792058c1504047814209bc200802b2852094c0d3837f02920924023809f01b2015c26b86430c36051e3ee83c080af02841b682a300ad03be248827e8123009c907402b812214bc04880ef031600ac20183d30c7e051c38981490a6e0c8c13484390876059c135c53924520df2134c36502cf11b41aa4147812203bc201863f0afa062c01581490e8a051c29b814f0646518c0b3826906ca0d52100c53909020854100805b04cb0a6487c418b8e0a14c4a00857c81df09940c580ef0056024429c8537055e053c21c925706aa034c06f80e314f624f2134c53901d22312132c0910a6e02440c5802b041a053c92b84cc831714d404840ef812214d4048853701de039401580910292053c92b818b14aa2e8c09b835506ca0b9a0c5c0e505f60d52015c02b01df14bc048402b81220c9c138802b01dd06161f581ce80571a94285850d030a04cc3b0870f0e160bd40158771031612b4617418b880618fc352859d087100ae09984030a9a190c39d80bd0a0e10ec21c826b15aa0faca3f802a830b1d842be8527100e01340c5854d04ea09cc01583a713be0614118c3eb04d210e2077c09105ea0c9c13882310dc615f429382fd0c8e14dc0a7927d28c6099492b80ef05d2382c2e740ef8dc615f417e80ee84cb0244193827105ea08c4371857d029e518c93e853705fa212413280ef991a0edc1a7838101dd0996371857d01360394136843b0772) (q (ReplayFast.packedGroup 6 0x162437b8363001a055c0a588a1207e3b7c9368db90ef240ba024c54100030004021c04904550006145907509aa010c09880011dbe15f4201814b02a204e42a68e4b207e3d440bc853700de04a48179067066a081481b4043800241d41ee8ede804f162c0cd4001851641d426a8001004e010c0248081122e146467f40438002009c83a86c9051613542a88475117649b4234803f1f5641d402180819ea20a4429b90668087010c0ad806f015633fc2828128804f0a2c83a8e4b004e00d42a8804181ce4b9a000c28b20ea13540408551029e00047258279006a04fc7a8869120fa1bb4398925700810006040855120ea0a2c29b90670002162c4cd8f50810304c4115405382a20f72024c02709aa01241458d830381012602a903f026214dc2a0906720ea0fdc7a883dd02b63b7a013ce4b087a00d4115813100aa40fc160907b029e009c29a804920ce021c15e858d20f9009e72584d520ea09e44408026809304c429a9067035e41f401284e280830a9481b402b8a7a14ec83a852f20ce1bc483782951c9605541ea81e900a641440158551029213a40dd83c11ea20f4402084c708da4bfc4ff404193e21cac81783b7051d00ae23f872b205d009e92b90368023164413085b6801f0e9400790ab1d0e0aa489d400f845e0b242c490b305523a3a001c0110056000c13c8225004e0104007843b0102012429192ce804f01040078439087600440018027009213a41b5876107660d546f0940306160232040c3d10022000c015804114c201140078439093a29ec96d8e550a8901260088003005601045308225001e10e4024805987a206f2024c041044a003c0c3843a8083000c02280110056041c02c82af00820124106838280b707b4044404984de0114024843b299228740b9816b259e04ec356943b050a260202cc26f080201140838003002200ac0a48059174604dc1b2843904d610ea02cc26f0802052402c820d07810166137804906fa0cdc50e40499f8610e40b8404185622582001c003008a0044a048723029e08940078027087610e402c80810046020c024805b0dae4f7c0488a1b093a01040a4816d02d60f04069856f025e0d1c11640919caa02441e8835e81230524324851308d902362488c0c81071c8c112800f010210e4013940900220fc41b083e92802295417f87ee81031c8ca048225001e10e421d849f01de1b5c293854d00b6127c24883f110ae1fbc0f7833d27860a141fe92ce8007004436e94090e461c7c0a780031b72026c013825104e6250c0d184ad0786063c254877101a1000e36e871f0e061c8c04180810006141c00740818dba1c7c381872303a650240418011026611b405e80810a0e01241c540838e76020c6dc825081071cec36e94090e461c7c2be8703120a016417585070b4e003a001c6dd002202f4001853b0afa202448282eb010502060508080810710c42d34081808a004401585511cea398473d806d0dc604cc04081070d3614ec3a587451cf21e3439a80830e121ec474040839cf239dc1df8e7c810300ac0088e7504f2398403685510e46020473e8e77029a0d8a040c58d101239ec88086dd052e0b7a02dc02b002209e401380590092003c21d843900b60e2c01184711279016e0a4920714aa00ac0088279004e016402481ef001e10ec1cb84390aa2020402d82bb031a0b3426d849f0fde505c1f9811f06ad020636e859c80b3191c04185268093003c21d80490046159a024c0270022003c21d843909360e34913802b04f201242be890506220f3c2a880e900b60aec3bc8895025a028413d4049801e10e424d8011005609e436b80ee80830f8412e4027801e10e421d838d06fa126c29f80550731003e007804100aa0282007c041004e00440158551001e02340408049050e0a14058805927de074ca0084e9099e026402d82ad010e02ea040c01100561544040870d050a02c402c808102e616340e9853b099e024404cc2a90566022416090a88123016c5d682ad227a44ec89c85470219016613c83f5055d012624d8b17045e087c1a486dd0e06044a007c041004e004401585510092003c58b822f0dba1c7c3578059071a06aa02cc22f05362c5c4308d11028a088c0308363012202ea007c049004e004401582950aa202649f786d7256a366c00d800f00b202dc430813d017605f41c540bba27644f41b19142816f0e3462b8d5f08fa069204cc041004e00440158279055e026423680a081331a6c68182eb01ca03b426c92ce80930044015829501022604248814f24422024123801b04f203241494041885a009c1e78011005615447448e8700823a3c04c86f70b1239c42298cb311720d9c4078215082e117a020ce871d120124738808102e604f470f858b00ce0fdc745853b03a63a14728804109b9020658b882d045d01261be8339066e0c440408e1f1cc6162c37f84bb0505009e008802b0aa23f0c013837d0a72012419c8337016e02ec74480811c3e398c2c586ff0286066a05dc011066e02ec5268155060102ee17982390d6902de743910d052e0a94855882d2305012601380551f86004401580491d0e028604682148093009c7e18011009202661be85511d123a3c2c486f70102118445188bd08a5020603680671cc60cd470f4049811a0c04013cfc3002200ac01380990102450c738913b0092) (ReplayFast.packedGroup 6 0x5ac0b6897300bd00e67a0875c806300441cb83bb076e02244be82670daa1b4c8ef853b236d009e0138ea300aa05ac0b681dd03c6417c4b98fee804f01548a980110a82471c013918100620a7c155911f01124ee426091cd0f62472a018c027230200440028097012a0834015c439087601640034027802200141f0814f03ca077c7f782cf20bd0046391801080330ae40cc84248023009c02a801102d609e41a184310055004601893c30022019403a80eb0686027c08a894e802300c4013824f03ae077c00283ad06fe011401380550022086c0a08bd91bb62c2c011846501e60064124841516961152015c02700620414161826f04f201540b6816b01560ffc21c94c90231009e0138055008a0f7a013c02b04ae13c40138645060a091407a831d00062a342ed80e3041a269a013c02b004e095c2a280450c4e290402a87670612041c01c939b09e20524112803b296a038c0118927019a097c52c8a1d086a0b5c8c291a100ba464201dc225127900e602a816d01c600ac013872304ae00e40639407044235cc0e3403980aa05ac1b58051016100ae20085bb0c4d009e02a80af00aa0d4c0ec401f821600360cc893c800f06644d3400580aa04c400f80970a82053c14a853d004e00e40038df31bde458c8f091b90de200147ca815b0a1207cc2c98f390896401420181e503fe464c024912b053e01b45908b27164a157c2aa85d523da130404482d3118e0da4422817526ad001601c801f00aa03ec0b48243003e14f400391b9200a00fc07d854123c21b2402a91630072009c0a78097012a16642c981e5232600344228895063211ac8f68193098225f4002400d80ce1bc4096880f0e2e1184895859707c630448f540078072009c00f853d0a820154003815b048600ac006915107ee3e32006c027003e150401c800702b6090c01586f1026200ec0068f4b007e010201dc01f012e150414a80270072001c0ad8243029e164c010802b0d92025402a85510ab20d447c18f4b1f3e00fc0f281331f16001401d94b108ca3584198402b82623e6480780670b1607948cd812b0dd61bfc47b9130800f007c04a8055000e00e4013853d052a053c2a0809703e605a42c984030a1200ac2258043237e3cf4807855b03ca07fc5ae8b212336175402491f9098204d2021c05502d2142422581810086020c8a88fed03ca07fc8bf804925d24472024c18307c620ca021c05502d214242258f251e163b64364803f03ca3c6c01d8ef700d208740c2403b9ba20aac4788ddf1d9d00e6013801f0a7a150402a8131000201ac021815b03e6100c01d802b01021bc40438f251e161b2415e81d703be3d140378f1b02e6012477f81350bd623bc096880f007251ea043c08103e6100c0158055010645440eb81df00de45fc02487e9218d020e09883dc810307cc201802b00d6015409891bf22d23cf415e81d703be47dc807919b02e6012409a832d21d500ae098820f0102156c01591be81033c942ac8f4280df3fb480780531db100ee02a916323c246e479c806f0d92075c01d9005010211a444e8333118e02241db80490011020636486f10ac247a40248089055611e446340498dc61d82021c001004e007c29e814f0a820254a3380490086020402a813122c647847ca912b06261bc40eb8219053e2dc48028931054e029421d86bf134d020602a80811f323e0c7ba8f8d053e1b242f588ef025a06c41e793808103162c10c8bb88087007c0a780270002519c02493b900850126024806f0b162ee40d98cdc80df077c8c9404983be3e2a021d46700860002013c01f0a6e14f40a7854100aa473c8ac91b123aa014c797815b1f1e1ecc89180270002519c0ef91892772010e24681b0804f007c29b854123aa01548ac853d2362473c0298f2f02b63e3c3d99123029e025c12185990b263fec0f2918907c6057200fc01f00860124013840f09aa1c8c17240278092007c0218723004e043a024c049004e46e2024c01f0086473c208942923c1010e309891c807306d4231402b8afa083c14483dd0ac247a200fc01f007201d401580010e46075c9ed8fed200a10a48074039923a10040ca81c50056007c00081d70e46086c67e93da8057007c013c91d0802071427887d2803f007c38a819d004e010c75c84291d421c540ce80390c4e18447669295277e00aa021c0f1080a46e437c91ef0f62098c8f64039838a4dfa013c01f0e2a0674387803901e210148dc8df123de009c52e40398e2a06743878eb91a263b342148ea1004e00ae3d88eca804f1a9435885ed298e1e3431384f305da14ac2b585f6803f007c3918ec0803f007c39191e0803f1c8c21e82d5003e3624178401f887a0b540ce8001003e37f40ce8401038a18443039407020e47ec1b78f3d21d64e7c01c91310d9e0b6c04e4001a0de000482e80270056010c833841b0222392a021c02b004e00042e6905c8057009c000905d20ea101420c8e4b20ce4e6c075907f0f624202013c00100564172006c067004d0006006800109aa10f40e08d831c9500360248e4b000214d4833800d20fa010c26a806f0b163d44040903f0582163483d4081867207ba037c00d20fa01840218551000213540f7851d00de40bc3bc88951132203c45e846108ee043437f81571ea240dc19a903e80df000436e93de801b018402185510002))) (q (ReplayFast.packedGroup 6 0xeb4002816d0026016406e875300aa001c1d6800502da004c02c804d27860044004801518320fcc12c40158022004c003829505da01541d6800502d6016412b814f170e518c13c86530919004e02a8007075a00140b5816d2786087408d81170022053c0388d8d03ee123c0e881810026002416280148027140c18140078022004c0038008802700644ce8019002600840388055004a05b407b847b071e0f440fb8643094a018a012c019002601640108011029e00942a78733156d0096009807107a207dc0e1801300b20e3c008829507a207dc9e084bf089210e43248d730b9200944e540198022053c14a80550032076c05a93c325be084c0e88117119228cc1f987a5127e1a9c3c68c1902d90066008814f1b1a0a541e881f70499001e008814f052a0dd401281f70af229ba001c02d000e3ae4013802d0006001c720802900323a240088295029e00bc02a83e1075a05ac0b681d71c5a012c0de802b0012002c081856f098e1b5c2328a528057075c71680551cee0ebc1db84b1036617f475b83f112c2269c0158465023a2a8a014c40d037d00667448011052a053c72081d71c5a01540b58e7703b64f0c95f8eb5003233f408e8465018a079c0d98aa28033076c02a8019041a126425540078006001401480330062076c10693c3000e10e401c4031800600a40088005012a00c40cc8586806300442a08055001210dc0184033807e0012014c011000a0f8404b8095000601540de8029081a00cc28d88590926058c41883ab0012068c6d2403390c2066416c40298022053c014832100220014014809707c206f404a800d006500e682281d71fa900ce008854100aa002421d8031865209f2003c011012a001c00882950876208418a40298022001404b83e1037a0a5402a851b10b2058c0048329006200a40058465288e1d4a018c0110a82015452d8da50d6201cc270402989920154008800510b20f8428d82950076096a001c011052a053c02a8003005200c4002809707c20b3c0198fd5007206f4020832b10b2124c7b5825a8083004400283ad012a269c23286f5148652c43a980088073004414a814f039e01c42698025047a00e4120819117dd00e65938b1b165a2c942888b1c806700440018031012e053c00283e1059e00a4019815b089600e401fc20d1f8500e6008829500aa06f44d3832b10b200e2019c011000600c404b814f000a0f841678541012a00a401981bd007e001c430403f80220a5402a832b10b2124c7b58791046900ce7e183b9039d00c602a879702fd00a6001802d00220154014808904fa15044ca40298006004414a814f005a00bc02a80310066001404a80970a7a0f842c982cf03020f142d082b5053e443c01f81cf07f609dc01283af003202cc014403f9b1a016425a403380aa1d0c74440318022053c02a8541053601f486992b51b1a12a2001c011029e00b4017802700aa000c2a08857046200c40198960806300440a782310a8200bc02a8031006705b40328d10806300440a782310a82215c732853b1d2e015404484bd08da05ac4b98e2d006221443ae83cf0872083402140318daa49b494e815308d5000e0088003052a053c02a8031000a025404b859307c205ec01981cf07de296c015803b8a3610bc264803989a615c43c89000806701641068438806300440018295029e015413c816b02da06b402d807712e600ac05c82110992049a001c011029e00b401780550462000c0b68005012a025c29e859307c20eb41f280690afa060c00483b100c5000e008814f04620a545d382fd0702000a017c01103f607e449f8d08800700440998009009a053c4ef885504e61a6c05686a90d4e25e407b8ee1000636340e783af005500b6013801100aa021401d802d02d605b4017803104f200fc17781f7043a022c10889df0d3500c602a808502d601dc0b68011029e215c018804d1eca344426889df095e433a018c08500aa05b40b5897300be1bfc12a8077017203ec03080110262365c4b080930072205c40a83cf025a203c0e8844708c611840b7867f0ffe152415f80a9116e166c22282f6805f00ec0ee802700c202140088055026240e40f18fa7005e14ec1bd80891b2e0aa4019805d20d60d84a00402f83ba078c7d38055207202140b6803b004e0184008813120d2131c15b808b20d60edc053402d80760774013802f00820124042805502da05ac0308031043a25cc02f8043079e0164016804d12c200e2021c055095610e2020c011005e14ec01d81dd004e0184021804900a210e41e7806720aa40c402080350071019e21c83cf0876004429d808500aa0fac89580670072258414e8db700c900e60308011026200e2033cd97006a374c032c9df1209017e0f18fc080bb00440988093102e4a7402a903920aa40c4019837903aa11148358551059a512c83640518022053c042803100aa036a018c0110a76021402a8131207241548188041006a111404981e30c4a205c7d3858d253a00c4045404983ba00ec01788570001010e042846c8083015481c829d206100be008814f007607740138061010a01540988279008200048b191e1039e00fc15b83cf07de3ce4895802f0071010602a83d10a3213f40b5816d04ae045c0de80f70f2610e201fc011052a15d4045814f04221ba403f403b83d20774822808500aa) (q (ReplayFast.packedGroup 5 0x48a003d2ed047e2d943c28193072e1e44005820d202d00060d88000800b0854001c00d0022015400781f50752053c001800500120664294881d08fa006c04a82dd02d604742ca84910b9606544ac87e300c50016001858f001d000e0068011001e053c0f8800308ca001c02a8013288e038c52194b5004605b40b481a1052a14240d48f47000a05cc02b800926b21f744e28795002a011c21c8fc30ae207ac78b914500a64662004c0090021003e02a800f004a05b2007c007127a001c008805503b6083428384df044a0a543a980050146507c014400d801a10c4010400d803e01540b5816d0156001c006812f00f6003c00880190012053c09881fd01c6031406180c108622ea2007c431000e116c00e800f00aa007c0b5816d0156001c0068203068e0044013893d03ea0ea40a7849103b6127c04682950a2a1d4c1f39489039200241d98062804f015400f816d000e01e200ec00708b6004414a81db000e003400e803d00aa007c0b5816d0156001c00682030a2a1d4c76181dd20ed0076008829503b6015400f816b02da02ac003800d129e080c1ce893d01c603540a785150ea6170c0d8801100aa04c47229033207600d4222400f80aa007c0b5816d0156001c0068203001e065c49e81db093e1194071801d0a2a1d4c262400f803e01540b5816d0156001c0068203073a065c0078aeb1f860072007c055003e05ac0b680ab000e0034101812f0022059414a8a0a801b00ac24d802f0022053c0068055003e05ac08e8007039a0e4c277803102da0db40138199134e0b644cf8953001d009e015849b001a00440a78055003e05ac08e8007039a07e41c9827706da002401786d7004e4fbc1174027800e009c4d3400d8022053c017802b09360db402a801f02d604741d0802d069200c4143800c801f2414007400d8022001ca00800c805f0db402a801f02d60474017843a801b0034004403186da015400f816b023a004400c8009005f0664010402d893649f493f82cb08ae08ea015c00706da015400f816b023a00ac016801d001a10d2016c00714520664215841d08422e6a00ec01f000e0044098814f0a6a073c0018813005a077400e9042805b06c471d402b8022053c1b68055003e05b40b580070022045414a841311d609e40d6807909f500a6065866b0391009e008820901c60682012c005000e160200fc011029e00141068011012a02140038295003d0086003893c803301540b682ef04f1005624d89e8800f001c009805909fa08340848011000e053c27e820d00e205da009c01100aa025c06f816c800f0154003820d0a0e24ec28f8f27189d001e00382ed00aa) (ReplayFast.packedGroup 4 0x90002053c0068003092e001400383ad0a0e23ac5524009801a000c000814f0772004c00482790d2210c2004c00d000612fc0028001029e271c003844311d6141a003c48500190006137800d000612fc00080130c26001c391815e800f003400084c90e46003c0068003097e184c01080131d8207941d68279003e013c4014005808a001c001800d0002063c2648005006d001e0068003299212fc1dc818f03ee0004239842f01c20e3442c80ff00122a1425989ca8007004400680010992008a000c00d041a000400180450015000e0f3800c800300340f3801504de0a5400a8007000600342178cfd255212fc0004007800e00342398b1f002a09bc14a8cfd26ba005c47d80f90905005e00a826f052a006c0068473163e33f49ae82170022004c00e81250ea63b7470b81e11e2500560a7802100261c8c760800f87da003c5954013801a079c009800d097e063c00b820d0a0e1854022800506ee0062006c01500e20032011c00f16210036006800f16a5001e0a48306800b001c0024021811e001200fc1010009007605f80048007000c4d7401b800626fa00cc0031a9500569b0800480273fe4002401184660012007c23f000900361258004800317ec00040098942)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39581 : (runProg 6 (evenMask 217) (s39581,get4 s39581 0) p39581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h56 h60 h64 h76 h80 h84 h103 h104 h108 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s39581 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,(R Z7269 u104 104),(R u1 Z3 1)⟩,⟨(R u16 Z685 16),Z4382,Z7846,(R u16 Z685 16)⟩,⟨Z1407,(R (R (R Z5386 u56 56) u84 84) u120 120),Z1407,Z1407⟩,⟨(R Z2212 u44 44),Z6678,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨(R u65 Z130 65),Z3589,(R Z7397 u64 64),(R u65 Z130 65)⟩,⟨Z960,Z4757,Z960,Z960⟩,⟨(R u93 Z1534 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2395 45),Z6827,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z310,Z3816,Z7573,Z310⟩,⟨Z1140,(R (R Z4899 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1786,Z5982,Z1786,Z1786⟩,⟨(R u113 Z2602 113),Z6971,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4158 u103 103),(R Z7697 u104 104),(R u65 Z446 65)⟩,⟨(R Z1251 u120 120),Z5213,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1975,Z6362,Z1975,Z1975⟩,⟨(R u60 Z2959 60),Z7114,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3372,Z7311,(R u65 Z28 65)⟩,⟨(R Z771 u80 80),Z4527,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u60 Z1426 60),(R Z5456 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 Z2273 108),Z6742,(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3644,Z7508,(R (R Z192 u76 76) u84 84)⟩,⟨Z997,(R Z4784 u84 84),Z997,Z997⟩,⟨(R u93 Z1593 93),(R (R Z5698 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2495 49),(R Z6847 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z340,Z3868,Z7599,Z340⟩,⟨Z1169,(R Z5079 u84 84),Z1169,Z1169⟩,⟨Z1824,Z6058,Z1824,Z1824⟩,⟨(R (R Z2678 u84 84) u124 124),Z6995,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z505,Z4194,Z7727,Z505⟩,⟨Z1329,Z5259,Z1329,Z1329⟩,⟨Z2032,(R Z6418 u104 104),Z2032,Z2032⟩,⟨(R u60 Z3009 60),Z7174,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,Z7343,(R u1 Z45 1)⟩,⟨(R u16 (R u12 Z789 12) 16),Z4599,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u29 Z1473 29),Z5511,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),(R Z6771 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z262,Z3708,Z7526,Z262⟩,⟨(R u93 Z1070 93),(R (R Z4809 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1657 u80 80),(R (R Z5748 u56 56) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2521 113),(R Z6873 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3991,Z7638,(R u16 Z361 16)⟩,⟨Z1191,Z5127,Z1191,Z1191⟩,⟨(R u108 Z1864 108),Z6134,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2757 u56 56),Z7029,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z554,(R (R Z4239 u56 56) u120 120),Z7760,Z554⟩,⟨Z1353,(R (R Z5303 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u109 Z2115 109),Z6486,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7219 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3539,Z7364,(R u1 Z92 1)⟩,⟨Z894,(R (R Z4679 u56 56) u120 120),Z894,Z894⟩,⟨(R u29 Z1501 29),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),Z6806,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z287,Z3759,(R (R Z7545 u64 64) u104 104),Z287⟩,⟨Z1119,(R Z4851 u103 103),Z1119,Z1119⟩,⟨Z1735,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2554 113),Z6946,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z391,(R (R Z4036 u56 56) u120 120),(R Z7665 u104 104),Z391⟩,⟨Z1212,(R Z5166 u103 103),Z1212,Z1212⟩,⟨Z1943,Z6218,Z1943,Z1943⟩,⟨(R (R Z2811 u56 56) u63 63),Z7090,(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4306 u84 84),(R (R Z7807 u64 64) u104 104),(R u12 Z573 12)⟩,⟨Z1385,(R Z5343 u84 84),Z1385,Z1385⟩,⟨(R u108 Z2165 108),Z6586,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3245 127),(R Z7247 u64 64),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3331,Z7279,(R u1 Z11 1)⟩,⟨Z696,(R (R Z4406 u56 56) u120 120),Z696,Z696⟩,⟨Z1411,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1411,Z1411⟩,⟨(R u108 Z2218 108),(R Z6686 u64 64),(R u108 Z2218 108),(R u108 Z2218 108)⟩⟩,⟨⟨(R u12 Z155 12),Z3596,Z7492,(R u12 Z155 12)⟩,⟨(R Z983 u84 84),Z4763,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1554 29),(R (R Z5639 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),(R Z6831 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z318,Z3823,(R Z7577 u64 64),Z318⟩,⟨Z1144,Z5064,Z1144,Z1144⟩,⟨Z1791,(R Z5998 u104 104),Z1791,Z1791⟩,⟨(R u113 Z2612 113),Z6976,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u12 Z460 12),Z4164,(R Z7704 u64 64),(R u12 Z460 12)⟩,⟨(R u29 Z1255 29),(R Z5227 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1983,(R Z6369 u104 104),Z1983,Z1983⟩,⟨Z2990,Z7125,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,Z7316,(R u65 Z32 65)⟩,⟨Z776,(R (R Z4538 u56 56) u120 120),Z776,Z776⟩,⟨(R u12 Z1430 12),(R (R Z5469 u56 56) u120 120),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6754,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩⟩,⟨⟨Z218,Z3651,Z7512,Z218⟩,⟨Z1001,(R Z4788 u84 84),Z1001,Z1001⟩,⟨(R u16 Z1623 16),Z5718,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2508 113),Z6852,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3876,(R Z7608 u104 104),(R Z349 u103 103)⟩,⟨Z1173,(R Z5083 u84 84),Z1173,Z1173⟩,⟨Z1831,Z6078,Z1831,Z1831⟩,⟨(R u49 Z2682 49),Z7003,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z509 u76 76),Z4210,Z7735,(R Z509 u76 76)⟩,⟨Z1336,(R (R Z5264 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2041,Z6442,Z2041,Z2041⟩,⟨(R u127 Z3043 127),Z7183,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,Z7348,(R u65 Z65 65)⟩,⟨(R u16 Z793 16),(R (R Z4607 u56 56) u120 120),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1484 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6776,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z269,Z3718,(R Z7531 u104 104),Z269⟩,⟨(R u93 Z1083 93),Z4819,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5772,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6877 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z365,Z4007,Z7643,Z365⟩,⟨Z1196,Z5139,Z1196,Z1196⟩,⟨(R u45 Z1886 45),Z6154,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2779,Z7050,Z2779,Z2779⟩⟩,⟨⟨Z558,(R Z4256 u84 84),(R Z7771 u104 104),Z558⟩,⟨Z1357,(R Z5317 u84 84),Z1357,Z1357⟩,⟨(R u109 Z2128 109),(R Z6502 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3181 u64 64),Z7228,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3546,(R Z7371 u104 104),(R u1 Z102 1)⟩,⟨Z908,(R (R Z4695 u56 56) u120 120),Z908,Z908⟩,⟨(R u29 Z1506 29),Z5579,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),Z6813,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z291,Z3765,Z7555,Z291⟩,⟨Z1125,Z4857,Z1125,Z1125⟩,⟨Z1750,(R (R Z5848 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u113 Z2558 113),Z6950,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4124,(R Z7677 u64 64),(R (R Z403 u80 80) u104 104)⟩,⟨Z1222,Z5181,Z1222,Z1222⟩,⟨Z1949,Z6250,Z1949,Z1949⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7094 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4327,(R (R Z7811 u64 64) u104 104),(R u16 (R u12 Z582 12) 16)⟩,⟨Z1391,(R Z5350 u84 84),Z1391,Z1391⟩,⟨(R u108 Z2174 108),(R Z6614 u104 104),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7253,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,Z7284,(R u65 Z20 65)⟩,⟨(R Z720 u80 80),Z4450,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u12 Z1416 12),(R Z5423 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 Z2223 108),Z6719,(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨(R u12 Z161 12),Z3619,Z7498,(R u12 Z161 12)⟩,⟨Z988,Z4769,Z988,Z988⟩,⟨(R u29 Z1567 29),Z5654,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z6836,Z2435,Z2435⟩⟩,⟨⟨Z323,Z3854,Z7582,Z323⟩,⟨Z1148,(R (R Z5069 u56 56) u120 120),Z1148,Z1148⟩,⟨(R Z1813 u103 103),Z6022,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2616 113),Z6986,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4174 u56 56) u120 120),(R Z7709 u104 104),(R u12 Z472 12)⟩,⟨(R u93 Z1287 93),(R Z5239 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1989,Z6382,Z1989,Z1989⟩,⟨(R Z2995 u124 124),(R Z7146 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3422,(R Z7324 u104 104),(R u1 Z37 1)⟩,⟨(R u16 Z781 16),Z4553,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5477 u56 56) u120 120),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2301 45),Z6759,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,Z7517,(R u65 Z232 65)⟩,⟨Z1005,(R (R (R Z4795 u56 56) u84 84) u120 120),Z1005,Z1005⟩,⟨Z1641,(R Z5726 u103 103),Z1641,Z1641⟩,⟨(R u113 Z2512 113),(R Z6858 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z353,Z3881,(R Z7622 u64 64),Z353⟩,⟨Z1178,Z5093,Z1178,Z1178⟩,⟨Z1847,Z6094,Z1847,Z1847⟩,⟨(R u113 Z2714 113),(R Z7010 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z518 12),Z4220,(R Z7740 u64 64),(R u12 Z518 12)⟩,⟨Z1344,Z5278,Z1344,Z1344⟩,⟨Z2052,Z6451,Z2052,Z2052⟩,⟨(R u60 Z3054 60),Z7204,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R Z7352 u64 64),(R u65 Z69 65)⟩,⟨(R u16 Z797 16),(R Z4625 u103 103),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1489 93),Z5544,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),Z6795,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z276,Z3724,Z7536,Z276⟩,⟨Z1102,Z4831,Z1102,Z1102⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z6889,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z369,(R Z4019 u103 103),(R Z7651 u64 64),Z369⟩,⟨Z1200,Z5143,Z1200,Z1200⟩,⟨Z1924,Z6182,Z1924,Z1924⟩,⟨(R Z2783 u120 120),(R Z7067 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4278 u84 84),Z7782,(R Z562 u76 76)⟩,⟨Z1368,(R (R (R Z5323 u56 56) u84 84) u120 120),Z1368,Z1368⟩,⟨Z2145,Z6534,Z2145,Z2145⟩,⟨Z3196,Z7235,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,Z7383,(R u65 Z116 65)⟩,⟨(R Z931 u84 84),(R (R Z4714 u56 56) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1510 29),Z5601,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2364 109),Z6818,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z295,Z3794,Z7562,Z295⟩,⟨Z1132,Z4869,Z1132,Z1132⟩,⟨Z1757,Z5907,Z1757,Z1757⟩,⟨(R u49 Z2578 49),Z6955,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4131,(R Z7686 u64 64),(R u1 Z408 1)⟩,⟨(R Z1227 u56 56),(R Z5194 u84 84),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1967,Z6270,Z1967,Z1967⟩,⟨(R u113 Z2927 113),Z7101,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4338 u103 103),Z7833,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1395,(R Z5367 u84 84),Z1395,Z1395⟩,⟨(R u108 Z2178 108),(R (R Z6626 u64 64) u104 104),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3293 127),Z7259,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,Z7307,(R u65 Z24 65)⟩,⟨(R u16 Z729 16),(R (R Z4498 u56 56) u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u12 Z1421 12),Z5436,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2235,Z6727,Z2235,Z2235⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3635,Z7503,(R (R Z188 u76 76) u84 84)⟩,⟨Z993,Z4775,Z993,Z993⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5676 u56 56) u120 120),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6842,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z329,Z3861,Z7591,Z329⟩,⟨Z1160,(R Z5075 u84 84),Z1160,Z1160⟩,⟨Z1818,Z6038,Z1818,Z1818⟩,⟨(R u60 Z2648 60),Z6990,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z492,Z4183,Z7720,Z492⟩,⟨Z1316,Z5245,Z1316,Z1316⟩,⟨Z1999,Z6402,Z1999,Z1999⟩,⟨Z2999,(R Z7162 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3437,(R Z7335 u104 104),(R u1 Z41 1)⟩,⟨(R u16 Z785 16),(R Z4589 u103 103),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5490 u56 56) u120 120),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2314 109),Z6767,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z247,Z3689,(R Z7521 u64 64),Z247⟩,⟨Z1009,Z4802,Z1009,Z1009⟩,⟨Z1650,Z5736,Z1650,Z1650⟩,⟨(R u113 Z2516 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z357,Z3982,Z7633,Z357⟩,⟨Z1184,(R Z5107 u103 103),Z1184,Z1184⟩,⟨Z1854,Z6118,Z1854,Z1854⟩,⟨(R Z2731 u125 125),(R (R Z7015 u64 64) u104 104),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z531,Z4231,(R (R Z7747 u64 64) u104 104),Z531⟩,⟨Z1348,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1348,Z1348⟩,⟨Z2083,Z6470,Z2083,Z2083⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7209,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3527,Z7357,Z88⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1494 93),Z5554,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),Z6801,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z283,Z3738,(R Z7541 u104 104),Z283⟩,⟨Z1112,Z4840,Z1112,Z1112⟩,⟨Z1729,(R (R Z5812 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u113 Z2550 113),(R Z6916 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z373 16),Z4030,(R Z7659 u64 64),(R u16 Z373 16)⟩,⟨Z1204,(R (R Z5153 u56 56) u120 120),Z1204,Z1204⟩,⟨Z1936,Z6198,Z1936,Z1936⟩,⟨Z2787,Z7085,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z567 12),(R Z4288 u84 84),Z7789,(R u12 Z567 12)⟩,⟨Z1381,(R (R Z5332 u84 84) u103 103),Z1381,Z1381⟩,⟨(R Z2158 u44 44),Z6554,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3208 u125 125),Z7243,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,Z7390,(R u65 Z126 65)⟩,⟨Z936,(R Z4752 u84 84),Z936,Z936⟩,⟨(R u93 Z1530 93),Z5608,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2383 45),Z6823,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z299,Z3806,Z7568,Z299⟩,⟨Z1136,(R (R Z4885 u56 56) u120 120),Z1136,Z1136⟩,⟨Z1762,Z5962,Z1762,Z1762⟩,⟨(R u49 Z2588 49),Z6960,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z421 1),Z4146,Z7692,(R u1 Z421 1)⟩,⟨Z1241,(R (R Z5200 u84 84) u103 103),Z1241,Z1241⟩,⟨(R Z1971 u104 104),Z6286,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2942 u125 125),Z7108,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4354 u56 56) u120 120),(R Z7841 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1402,(R (R Z5374 u84 84) u103 103),Z1402,Z1402⟩,⟨Z2187,Z6662,Z2187,Z2187⟩,⟨(R (R Z3316 u120 120) u124 124),Z7263,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,(R Z7270 u104 104),(R u1 Z4 1)⟩,⟨(R u16 Z686 16),Z4386,(R Z7848 u64 64),(R u16 Z686 16)⟩,⟨Z1408,(R (R (R Z5399 u56 56) u84 84) u120 120),Z1408,Z1408⟩,⟨(R Z2213 u44 44),Z6681,(R Z2213 u44 44),(R Z2213 u44 44)⟩⟩,⟨⟨Z139,Z3591,Z7489,Z139⟩,⟨Z962,Z4758,Z962,Z962⟩,⟨(R u93 Z1535 93),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2397 45),(R Z6828 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z314,Z3817,Z7574,Z314⟩,⟨Z1141,(R Z5057 u84 84),Z1141,Z1141⟩,⟨Z1787,Z5986,Z1787,Z1787⟩,⟨(R u113 Z2603 113),Z6972,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4160 u103 103),Z7699,(R u65 Z447 65)⟩,⟨(R (R Z1252 u84 84) u120 120),Z5217,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R Z1976 u104 104),Z6365,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u60 Z2962 60),(R Z7117 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3373,(R Z7312 u104 104),(R u65 Z29 65)⟩,⟨(R Z772 u80 80),Z4531,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u12 Z1427 12),Z5458,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u108 Z2279 108),Z6751,(R u108 Z2279 108),(R u108 Z2279 108)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3645,Z7509,(R (R Z193 u76 76) u84 84)⟩,⟨Z998,(R Z4785 u84 84),Z998,Z998⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5703 u56 56) u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2505 49),(R Z6848 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z343,Z3873,(R Z7604 u64 64),Z343⟩,⟨Z1170,(R (R Z5080 u84 84) u103 103),Z1170,Z1170⟩,⟨Z1825,Z6062,Z1825,Z1825⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6996,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4195,(R Z7731 u64 64),(R Z506 u76 76)⟩,⟨Z1330,(R Z5260 u103 103),Z1330,Z1330⟩,⟨Z2034,Z6426,Z2034,Z2034⟩,⟨(R u127 Z3037 127),Z7176,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,Z7344,(R u65 Z62 65)⟩,⟨(R u16 (R u12 Z790 12) 16),Z4604,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u29 Z1474 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z6773,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z263,Z3710,Z7527,Z263⟩,⟨(R u93 Z1076 93),Z4811,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1658 u80 80),(R Z5753 u103 103),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2522,Z6874,Z2522,Z2522⟩⟩,⟨⟨(R u16 Z362 16),Z3994,Z7639,(R u16 Z362 16)⟩,⟨Z1192,Z5133,Z1192,Z1192⟩,⟨(R Z1867 u104 104),(R Z6138 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2768,(R Z7030 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z555,(R (R Z4240 u56 56) u120 120),Z7761,Z555⟩,⟨Z1354,(R (R Z5308 u56 56) u120 120),Z1354,Z1354⟩,⟨(R u109 Z2116 109),(R Z6490 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3158,Z7221,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3540,Z7366,(R u1 Z99 1)⟩,⟨Z904,Z4687,Z904,Z904⟩,⟨(R u29 Z1502 29),(R (R Z5568 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z6807,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z288,Z3760,Z7552,Z288⟩,⟨Z1120,Z4852,Z1120,Z1120⟩,⟨Z1736,(R (R Z5839 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z6947,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4043,(R (R Z7666 u64 64) u104 104),(R Z400 u80 80)⟩,⟨Z1213,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1213,Z1213⟩,⟨Z1945,Z6238,Z1945,Z1945⟩,⟨(R (R Z2812 u56 56) u63 63),Z7091,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R Z4308 u84 84),(R Z7808 u104 104),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1388,(R Z5345 u84 84),Z1388,Z1388⟩,⟨(R u108 Z2166 108),Z6590,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3246 127),Z7248,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3333,Z7280,(R u1 Z12 1)⟩,⟨Z714,Z4427,Z714,Z714⟩,⟨Z1412,(R (R (R Z5413 u56 56) u84 84) u120 120),Z1412,Z1412⟩,⟨(R u108 Z2219 108),Z6690,(R u108 Z2219 108),(R u108 Z2219 108)⟩⟩,⟨⟨Z157,Z3613,(R Z7493 u104 104),Z157⟩,⟨(R Z984 u84 84),(R (R Z4764 u56 56) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1555 29),(R (R Z5643 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6833,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z320,Z3824,Z7578,Z320⟩,⟨Z1145,(R Z5065 u103 103),Z1145,Z1145⟩,⟨Z1799,Z6006,Z1799,Z1799⟩,⟨(R u113 Z2613 113),(R Z6981 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z466,Z4167,(R Z7706 u104 104),Z466⟩,⟨(R u29 Z1267 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1984,(R Z6370 u104 104),Z1984,Z1984⟩,⟨Z2991,(R Z7127 u64 64),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3384,Z7317,(R u65 Z34 65)⟩,⟨(R u16 (R u12 Z778 12) 16),(R (R Z4539 u56 56) u120 120),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5473 u103 103),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z6755,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,Z7513,(R u65 Z221 65)⟩,⟨Z1002,(R Z4789 u84 84),Z1002,Z1002⟩,⟨(R Z1628 u64 64),Z5719,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2509 113),Z6853,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3877,(R (R Z7611 u64 64) u104 104),(R Z350 u103 103)⟩,⟨Z1174,(R (R (R Z5084 u56 56) u84 84) u120 120),Z1174,Z1174⟩,⟨Z1834,Z6082,Z1834,Z1834⟩,⟨Z2705,Z7004,Z2705,Z2705⟩⟩,⟨⟨(R Z511 u76 76),Z4211,Z7736,(R Z511 u76 76)⟩,⟨Z1337,Z5266,Z1337,Z1337⟩,⟨Z2043,(R Z6446 u64 64),Z2043,Z2043⟩,⟨(R u127 Z3044 127),(R Z7187 u64 64),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,Z7349,(R u65 Z66 65)⟩,⟨(R u16 (R u12 Z794 12) 16),(R (R Z4608 u56 56) u120 120),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u93 Z1485 93),Z5533,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,(R Z6778 u64 64),Z2329,Z2329⟩⟩,⟨⟨Z270,Z3719,Z7533,Z270⟩,⟨Z1091,(R (R Z4822 u56 56) u120 120),Z1091,Z1091⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5775 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6882 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z366,Z4008,(R Z7644 u104 104),Z366⟩,⟨Z1197,(R Z5140 u103 103),Z1197,Z1197⟩,⟨(R u109 Z1905 109),Z6162,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,(R Z7052 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R Z559 u76 76),(R Z4258 u84 84),(R Z7773 u104 104),(R Z559 u76 76)⟩,⟨Z1358,(R Z5318 u84 84),Z1358,Z1358⟩,⟨Z2133,Z6510,Z2133,Z2133⟩,⟨(R Z3182 u64 64),Z7229,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3547,(R Z7372 u104 104),(R u1 Z103 1)⟩,⟨Z926,(R (R Z4696 u56 56) u120 120),Z926,Z926⟩,⟨(R u29 Z1507 29),(R (R Z5582 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),Z6814,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z292,Z3767,(R Z7556 u64 64),Z292⟩,⟨Z1127,Z4859,Z1127,Z1127⟩,⟨Z1751,(R (R Z5853 u56 56) u120 120),Z1751,Z1751⟩,⟨Z2575,(R Z6951 u104 104),Z2575,Z2575⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z4126 u84 84),Z7679,(R (R Z404 u80 80) u104 104)⟩,⟨(R Z1224 u56 56),(R (R Z5183 u56 56) u120 120),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1956,Z6254,Z1956,Z1956⟩,⟨Z2893,Z7095,Z2893,Z2893⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),Z4333,(R (R Z7814 u64 64) u104 104),(R (R u12 Z589 12) u44 44)⟩,⟨Z1392,(R Z5353 u84 84),Z1392,Z1392⟩,⟨(R u108 Z2175 108),(R Z6618 u104 104),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7254,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,Z7285,(R u65 Z21 65)⟩,⟨(R Z721 u80 80),(R (R Z4454 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u60 Z1417 60),Z5426,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2224 108),Z6720,(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨Z164,Z3620,(R Z7500 u64 64),Z164⟩,⟨Z990,Z4770,Z990,Z990⟩,⟨(R u93 Z1580 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6838 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z324,Z3858,Z7583,Z324⟩,⟨Z1154,Z5071,Z1154,Z1154⟩,⟨(R Z1814 u103 103),(R Z6026 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2617 113),Z6987,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4175 u56 56) u120 120),(R (R Z7711 u64 64) u104 104),(R u12 Z475 12)⟩,⟨(R u93 Z1292 93),Z5240,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1994,Z6386,Z1994,Z1994⟩,⟨(R Z2996 u124 124),(R Z7147 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3427,Z7327,(R u1 Z38 1)⟩,⟨(R u16 (R u12 Z782 12) 16),Z4556,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5479,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2302 45),Z6760,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3682,Z7518,(R u65 Z233 65)⟩,⟨Z1006,Z4799,Z1006,Z1006⟩,⟨Z1643,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1643,Z1643⟩,⟨(R u113 Z2513 113),(R Z6859 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z354,Z3978,Z7624,Z354⟩,⟨Z1179,Z5096,Z1179,Z1179⟩,⟨Z1848,Z6102,Z1848,Z1848⟩,⟨(R u113 Z2719 113),(R Z7011 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4223 u103 103),(R Z7742 u104 104),(R u12 Z519 12)⟩,⟨Z1345,(R (R Z5281 u56 56) u120 120),Z1345,Z1345⟩,⟨(R Z2053 u56 56),Z6454,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u60 Z3056 60),Z7205,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,Z7353,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4627 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1490 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),Z6797,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z277,Z3733,Z7537,Z277⟩,⟨Z1107,(R (R Z4834 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5798 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6893 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4020 u103 103),(R Z7652 u104 104),(R u16 Z370 16)⟩,⟨Z1201,(R (R Z5144 u56 56) u120 120),Z1201,Z1201⟩,⟨Z1930,Z6186,Z1930,Z1930⟩,⟨(R Z2784 u120 120),Z7082,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4280 u84 84),Z7783,(R Z563 u76 76)⟩,⟨Z1369,(R Z5329 u84 84),Z1369,Z1369⟩,⟨Z2154,(R Z6538 u104 104),Z2154,Z2154⟩,⟨Z3198,Z7239,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,Z7384,(R u65 Z117 65)⟩,⟨(R Z932 u84 84),(R (R Z4715 u56 56) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1527 93),Z5603,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2365 109),Z6819,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z296,Z3795,(R Z7563 u64 64),Z296⟩,⟨Z1133,(R (R Z4872 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1759,Z5935,Z1759,Z1759⟩,⟨(R u49 Z2579 49),Z6956,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4132,Z7688,(R u1 Z414 1)⟩,⟨Z1229,(R Z5197 u84 84),Z1229,Z1229⟩,⟨Z1968,Z6274,Z1968,Z1968⟩,⟨(R u113 Z2928 113),Z7103,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4348,Z7834,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1396,(R Z5368 u84 84),Z1396,Z1396⟩,⟨Z2179,(R (R Z6627 u64 64) u104 104),Z2179,Z2179⟩,⟨(R u127 Z3294 127),Z7260,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,Z7308,(R u65 Z25 65)⟩,⟨Z750,Z4519,Z750,Z750⟩,⟨(R u60 Z1422 60),(R (R Z5439 u56 56) u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2241,Z6735,Z2241,Z2241⟩⟩,⟨⟨(R Z189 u76 76),Z3639,(R Z7504 u104 104),(R Z189 u76 76)⟩,⟨Z994,(R Z4776 u103 103),Z994,Z994⟩,⟨(R u93 Z1590 93),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),Z6843,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z331,Z3863,Z7592,Z331⟩,⟨Z1161,(R Z5076 u84 84),Z1161,Z1161⟩,⟨Z1819,Z6046,Z1819,Z1819⟩,⟨(R Z2651 u56 56),(R Z6991 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z502,Z4184,(R Z7722 u64 64),Z502⟩,⟨Z1321,Z5247,Z1321,Z1321⟩,⟨Z2001,Z6406,Z2001,Z2001⟩,⟨(R u60 Z3003 60),Z7164,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3451,Z7338,(R u1 Z42 1)⟩,⟨(R u16 Z786 16),(R Z4590 u103 103),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5495 u56 56) u120 120),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2315 109),Z6768,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z255,Z3690,Z7522,Z255⟩,⟨Z1042,Z4804,Z1042,Z1042⟩,⟨(R Z1653 u80 80),(R (R Z5739 u56 56) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2517 113),Z6869,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3983,Z7634,(R u16 Z358 16)⟩,⟨Z1186,(R (R Z5111 u56 56) u120 120),Z1186,Z1186⟩,⟨(R u108 Z1858 108),Z6122,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2734,Z7022,Z2734,Z2734⟩⟩,⟨⟨Z538,Z4234,Z7754,Z538⟩,⟨Z1349,(R (R Z5294 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u45 Z2084 45),Z6474,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7212,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3528,Z7358,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4651,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1496 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),Z6802,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z284,Z3739,(R Z7542 u104 104),Z284⟩,⟨Z1114,(R (R Z4845 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1730,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1730,Z1730⟩,⟨(R u113 Z2551 113),Z6918,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z380,Z4032,(R Z7661 u104 104),Z380⟩,⟨Z1206,(R Z5157 u103 103),Z1206,Z1206⟩,⟨Z1937,(R Z6202 u104 104),Z1937,Z1937⟩,⟨Z2803,Z7086,Z2803,Z2803⟩⟩,⟨⟨(R u12 Z568 12),(R Z4292 u84 84),(R Z7803 u104 104),(R u12 Z568 12)⟩,⟨Z1382,(R (R (R Z5336 u56 56) u84 84) u120 120),Z1382,Z1382⟩,⟨(R Z2159 u44 44),(R Z6570 u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3209 u125 125),Z7244,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3577,(R Z7391 u64 64),(R u65 Z127 65)⟩,⟨Z941,Z4753,Z941,Z941⟩,⟨(R u93 Z1531 93),Z5610,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2384 45),Z6824,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z300,Z3810,Z7569,Z300⟩,⟨Z1137,Z4887,Z1137,Z1137⟩,⟨Z1763,Z5966,Z1763,Z1763⟩,⟨(R u49 Z2589 49),(R Z6963 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4147,Z7693,(R u65 Z434 65)⟩,⟨(R Z1248 u84 84),(R (R (R Z5204 u56 56) u84 84) u120 120),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R Z1972 u104 104),Z6350,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2946,Z7109,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4355 u56 56) u120 120),(R Z7842 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1403,(R Z5376 u84 84),Z1403,Z1403⟩,⟨Z2189,Z6666,Z2189,Z2189⟩,⟨Z3317,(R Z7264 u64 64),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R (R Z7271 u64 64) u104 104),(R u1 Z5 1)⟩,⟨Z688,(R Z4390 u103 103),Z688,Z688⟩,⟨Z1409,(R Z5401 u84 84),Z1409,Z1409⟩,⟨(R Z2214 u44 44),Z6682,(R Z2214 u44 44),(R Z2214 u44 44)⟩⟩,⟨⟨Z141,Z3594,Z7490,Z141⟩,⟨Z979,Z4759,Z979,Z979⟩,⟨(R u93 Z1536 93),Z5633,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2409 109),Z6829,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z315,Z3818,Z7575,Z315⟩,⟨Z1142,Z5058,Z1142,Z1142⟩,⟨Z1788,Z5990,Z1788,Z1788⟩,⟨(R u113 Z2604 113),Z6973,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z455,Z4162,Z7702,Z455⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5218 u56 56) u120 120),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1978,Z6366,Z1978,Z1978⟩,⟨Z2965,(R Z7120 u104 104),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,Z7314,(R u65 Z30 65)⟩,⟨(R Z773 u80 80),Z4534,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u60 Z1428 60),(R (R Z5460 u56 56) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6752,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩⟩,⟨⟨Z194,Z3647,Z7510,Z194⟩,⟨Z999,(R Z4786 u84 84),Z999,Z999⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5713 u56 56) u120 120),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2506 113),Z6850,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z347,Z3874,(R Z7606 u104 104),Z347⟩,⟨Z1171,(R Z5081 u84 84),Z1171,Z1171⟩,⟨Z1828,Z6066,Z1828,Z1828⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7000 u64 64),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4196,(R Z7732 u64 64),(R Z507 u76 76)⟩,⟨Z1333,Z5262,Z1333,Z1333⟩,⟨Z2035,Z6430,Z2035,Z2035⟩,⟨(R u127 Z3038 127),Z7177,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R Z7345 u104 104),(R u65 Z63 65)⟩,⟨(R u16 Z791 16),(R (R Z4605 u56 56) u120 120),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1477 29),Z5522,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z6774,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z267,Z3715,Z7529,Z267⟩,⟨(R u93 Z1077 93),Z4815,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5762 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),Z6875,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z363,Z3996,Z7640,Z363⟩,⟨Z1193,(R (R Z5134 u56 56) u120 120),Z1193,Z1193⟩,⟨Z1871,Z6146,Z1871,Z1871⟩,⟨Z2770,(R Z7033 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z556,Z4247,(R Z7762 u64 64),Z556⟩,⟨Z1355,(R Z5313 u84 84),Z1355,Z1355⟩,⟨(R u109 Z2121 109),Z6494,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3179 u64 64),Z7224,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3543,Z7367,(R u1 Z100 1)⟩,⟨Z906,(R (R Z4693 u56 56) u120 120),Z906,Z906⟩,⟨(R u29 Z1504 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),(R Z6810 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z289,Z3762,Z7553,Z289⟩,⟨Z1122,Z4854,Z1122,Z1122⟩,⟨Z1737,(R (R Z5843 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2556 113),Z6948,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4122,Z7673,(R (R Z401 u80 80) u104 104)⟩,⟨Z1215,(R (R Z5174 u56 56) u120 120),Z1215,Z1215⟩,⟨Z1946,Z6242,Z1946,Z1946⟩,⟨(R u127 Z2828 127),Z7092,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4314,(R Z7809 u104 104),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1389,(R Z5347 u84 84),Z1389,Z1389⟩,⟨Z2170,(R Z6606 u104 104),Z2170,Z2170⟩,⟨(R u127 Z3254 127),(R Z7249 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3335,Z7281,(R u1 Z18 1)⟩,⟨(R Z718 u80 80),(R Z4438 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1413,Z5420,Z1413,Z1413⟩,⟨(R u108 Z2220 108),Z6694,(R u108 Z2220 108),(R u108 Z2220 108)⟩⟩,⟨⟨(R u12 Z158 12),Z3614,Z7495,(R u12 Z158 12)⟩,⟨(R Z985 u84 84),Z4766,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1564 29),Z5645,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),Z6834,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z321,Z3825,Z7579,Z321⟩,⟨Z1146,Z5067,Z1146,Z1146⟩,⟨Z1801,Z6010,Z1801,Z1801⟩,⟨(R u113 Z2614 113),Z6982,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z470 12),Z4170,(R Z7707 u104 104),(R u12 Z470 12)⟩,⟨(R u93 Z1281 93),Z5236,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1986,(R Z6371 u104 104),Z1986,Z1986⟩,⟨(R Z2993 u124 124),(R Z7136 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3385,Z7318,Z35⟩,⟨(R u16 Z779 16),(R (R Z4540 u56 56) u120 120),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5474,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u45 Z2297 45),(R Z6756 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3675,(R Z7514 u104 104),(R u65 Z226 65)⟩,⟨Z1003,(R Z4790 u84 84),Z1003,Z1003⟩,⟨Z1637,(R (R Z5721 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u113 Z2510 113),(R Z6855 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3878,Z7618,(R Z351 u103 103)⟩,⟨Z1175,(R Z5086 u84 84),Z1175,Z1175⟩,⟨Z1837,Z6086,Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z7006,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z512,Z4212,Z7737,Z512⟩,⟨Z1341,(R Z5269 u103 103),Z1341,Z1341⟩,⟨Z2045,Z6449,Z2045,Z2045⟩,⟨Z3045,Z7202,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,Z7350,(R u65 Z67 65)⟩,⟨(R u16 (R u12 Z795 12) 16),Z4615,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u93 Z1486 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z6793,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z273,Z3721,Z7534,Z273⟩,⟨Z1095,Z4827,Z1095,Z1095⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5779 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6883 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u16 Z367 16),Z4015,Z7646,(R u16 Z367 16)⟩,⟨Z1198,Z5141,Z1198,Z1198⟩,⟨(R u109 Z1906 109),Z6170,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2781 u120 120),Z7054,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4262 u84 84),(R Z7774 u104 104),(R Z560 u76 76)⟩,⟨Z1359,(R (R Z5319 u84 84) u103 103),Z1359,Z1359⟩,⟨Z2136,Z6514,Z2136,Z2136⟩,⟨Z3183,(R Z7230 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3550,(R Z7373 u104 104),(R u1 Z104 1)⟩,⟨Z927,Z4702,Z927,Z927⟩,⟨(R u29 Z1508 29),Z5587,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),Z6815,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z293,Z3773,Z7558,Z293⟩,⟨Z1128,(R (R Z4864 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1755,(R (R Z5858 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z6953,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4128 u84 84),Z7680,(R (R Z405 u80 80) u104 104)⟩,⟨(R Z1225 u56 56),(R (R Z5188 u56 56) u120 120),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1957,Z6258,Z1957,Z1957⟩,⟨(R u49 Z2895 49),Z7098,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z618,Z4334,(R (R Z7816 u64 64) u104 104),Z618⟩,⟨Z1393,(R Z5358 u84 84),Z1393,Z1393⟩,⟨(R u108 Z2176 108),(R Z6622 u104 104),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7256 u64 64),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R Z7286 u64 64),(R u65 Z22 65)⟩,⟨Z722,(R (R Z4455 u56 56) u120 120),Z722,Z722⟩,⟨(R u12 Z1419 12),(R (R Z5427 u56 56) u120 120),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u108 Z2225 108),(R Z6723 u104 104),(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨Z174,Z3632,Z7501,Z174⟩,⟨Z991,Z4772,Z991,Z991⟩,⟨(R u93 Z1581 93),(R Z5664 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 Z2467 108),Z6839,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z325,Z3859,Z7584,Z325⟩,⟨Z1155,(R Z5073 u84 84),Z1155,Z1155⟩,⟨Z1815,Z6030,Z1815,Z1815⟩,⟨Z2628,Z6988,Z2628,Z2628⟩⟩,⟨⟨Z478,(R (R Z4176 u56 56) u120 120),Z7718,Z478⟩,⟨Z1304,Z5242,Z1304,Z1304⟩,⟨Z1995,Z6394,Z1995,Z1995⟩,⟨Z2997,(R (R Z7151 u64 64) u104 104),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3433,Z7329,(R u1 Z39 1)⟩,⟨(R u16 (R u12 Z783 12) 16),(R Z4560 u103 103),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5482 u103 103),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2312 45),Z6761,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3684,Z7519,(R u65 Z239 65)⟩,⟨Z1007,Z4800,Z1007,Z1007⟩,⟨Z1645,(R Z5730 u103 103),Z1645,Z1645⟩,⟨(R u113 Z2514 113),(R Z6860 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3979,Z7625,(R u16 Z355 16)⟩,⟨Z1180,Z5097,Z1180,Z1180⟩,⟨(R u108 Z1852 108),Z6106,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2720 113),(R Z7012 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4224 u103 103),(R Z7743 u104 104),(R u12 Z522 12)⟩,⟨Z1346,Z5283,Z1346,Z1346⟩,⟨(R Z2055 u56 56),Z6458,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u60 Z3061 60),Z7206,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,(R Z7354 u104 104),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4634 u56 56) u103 103) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1491 93),Z5549,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),(R Z6798 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z281,Z3735,(R Z7538 u64 64),Z281⟩,⟨Z1108,Z4836,Z1108,Z1108⟩,⟨Z1712,(R (R Z5803 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2532 49),(R Z6900 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 Z371 16),Z4023,Z7654,(R u16 Z371 16)⟩,⟨Z1202,Z5146,Z1202,Z1202⟩,⟨Z1931,Z6190,Z1931,Z1931⟩,⟨Z2785,Z7083,Z2785,Z2785⟩⟩,⟨⟨Z564,(R (R Z4282 u84 84) u103 103),(R Z7786 u64 64),Z564⟩,⟨Z1375,(R Z5330 u84 84),Z1375,Z1375⟩,⟨Z2156,Z6546,Z2156,Z2156⟩,⟨(R Z3206 u125 125),(R Z7240 u104 104),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R Z7387 u64 64),(R u65 Z118 65)⟩,⟨(R Z933 u84 84),(R (R Z4716 u56 56) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1528 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2381,Z6820,Z2381,Z2381⟩⟩,⟨⟨Z297,Z3799,(R Z7565 u64 64),Z297⟩,⟨Z1134,Z4874,Z1134,Z1134⟩,⟨Z1760,Z5954,Z1760,Z1760⟩,⟨(R u49 Z2586 49),Z6957,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4134,(R Z7689 u104 104),(R u1 Z415 1)⟩,⟨Z1230,(R Z5198 u84 84),Z1230,Z1230⟩,⟨Z1969,Z6278,Z1969,Z1969⟩,⟨(R u113 Z2933 113),(R Z7106 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4350,Z7835,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1400,(R (R (R Z5369 u56 56) u84 84) u120 120),Z1400,Z1400⟩,⟨Z2180,Z6654,Z2180,Z2180⟩,⟨(R u127 Z3300 127),Z7261,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3359,Z7309,(R u65 Z26 65)⟩,⟨Z767,Z4520,Z767,Z767⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z5450 u56 56) u120 120),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u108 Z2269 108),Z6736,(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨(R Z190 u84 84),Z3641,Z7506,(R Z190 u84 84)⟩,⟨Z995,Z4779,Z995,Z995⟩,⟨(R u93 Z1591 93),(R (R Z5689 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2491 49),Z6844,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z332,Z3864,(R Z7596 u64 64),Z332⟩,⟨Z1165,(R Z5077 u84 84),Z1165,Z1165⟩,⟨Z1821,Z6050,Z1821,Z1821⟩,⟨(R (R Z2675 u120 120) u124 124),Z6992,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z503,(R Z4190 u84 84),Z7724,Z503⟩,⟨Z1322,Z5249,Z1322,Z1322⟩,⟨Z2003,Z6410,Z2003,Z2003⟩,⟨(R u60 Z3007 60),Z7165,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3455,Z7340,(R u1 Z43 1)⟩,⟨(R u16 Z787 16),(R Z4592 u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1469 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),Z6769,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z256,Z3691,(R Z7523 u104 104),Z256⟩,⟨(R u29 Z1044 29),(R Z4805 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1655 u80 80),Z5741,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2518 113),Z6870,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z359,Z3984,(R Z7635 u104 104),Z359⟩,⟨Z1187,Z5122,Z1187,Z1187⟩,⟨(R u108 Z1859 108),Z6126,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2742,(R Z7026 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z550,Z4236,Z7755,Z550⟩,⟨Z1350,Z5296,Z1350,Z1350⟩,⟨(R u45 Z2090 45),Z6478,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7215,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,(R Z7361 u64 64),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4659 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5559 u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2338 45),Z6803,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z285,Z3756,(R Z7543 u104 104),Z285⟩,⟨Z1116,Z4849,Z1116,Z1116⟩,⟨Z1733,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1733,Z1733⟩,⟨(R u113 Z2552 113),Z6927,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z382,(R (R Z4034 u56 56) u120 120),(R Z7662 u104 104),Z382⟩,⟨Z1207,Z5158,Z1207,Z1207⟩,⟨Z1940,Z6210,Z1940,Z1940⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z7087 u104 104),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R Z4294 u84 84),(R Z7804 u104 104),(R u16 (R u12 Z570 12) 16)⟩,⟨Z1383,(R Z5341 u84 84),Z1383,Z1383⟩,⟨(R Z2162 u44 44),Z6578,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3242 127),Z7245,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,(R Z7394 u64 64),(R u65 Z128 65)⟩,⟨Z957,Z4754,Z957,Z957⟩,⟨(R u93 Z1532 93),(R (R Z5613 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2386 45),Z6825,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z308,Z3811,(R Z7570 u104 104),Z308⟩,⟨Z1138,(R (R Z4890 u56 56) u120 120),Z1138,Z1138⟩,⟨Z1765,Z5974,Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z6965,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4148,Z7694,(R u65 Z440 65)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5208,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R Z1973 u104 104),Z6354,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u60 Z2957 60),(R Z7110 u104 104),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z671,(R (R Z4356 u56 56) u120 120),Z7844,Z671⟩,⟨Z1404,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1404,Z1404⟩,⟨Z2209,(R Z6670 u64 64),Z2209,Z2209⟩,⟨Z3318,(R Z7266 u104 104),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3328,Z7278,(R u1 Z8 1)⟩,⟨Z689,(R Z4392 u103 103),Z689,Z689⟩,⟨Z1410,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1410,Z1410⟩,⟨(R u108 Z2217 108),Z6683,(R u108 Z2217 108),(R u108 Z2217 108)⟩⟩,⟨⟨(R u12 Z149 12),Z3595,Z7491,(R u12 Z149 12)⟩,⟨Z980,(R Z4760 u103 103),Z980,Z980⟩,⟨Z1552,(R (R Z5634 u56 56) u120 120),Z1552,Z1552⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6830,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z316,Z3821,Z7576,Z316⟩,⟨Z1143,Z5062,Z1143,Z1143⟩,⟨Z1789,Z5994,Z1789,Z1789⟩,⟨(R u113 Z2605 113),(R Z6974 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z459,Z4163,Z7703,Z459⟩,⟨Z1254,Z5224,Z1254,Z1254⟩,⟨Z1981,Z6367,Z1981,Z1981⟩,⟨Z2978,Z7124,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3380,Z7315,(R u65 Z31 65)⟩,⟨(R Z774 u80 80),Z4536,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5464,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z6753,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3649,(R Z7511 u64 64),(R u1 Z195 1)⟩,⟨Z1000,(R Z4787 u84 84),Z1000,Z1000⟩,⟨Z1606,(R Z5717 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z6851,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3875,(R Z7607 u104 104),(R Z348 u103 103)⟩,⟨Z1172,(R Z5082 u84 84),Z1172,Z1172⟩,⟨Z1830,(R Z6070 u104 104),Z1830,Z1830⟩,⟨Z2681,(R Z7001 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R Z508 u76 76),Z4202,(R Z7733 u104 104),(R Z508 u76 76)⟩,⟨Z1335,Z5263,Z1335,Z1335⟩,⟨Z2039,Z6434,Z2039,Z2039⟩,⟨(R u127 Z3042 127),(R Z7180 u104 104),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,Z7347,(R u65 Z64 65)⟩,⟨(R u16 Z792 16),(R (R Z4606 u56 56) u120 120),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1483 29),Z5526,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),Z6775,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z268,Z3716,(R Z7530 u64 64),Z268⟩,⟨(R u93 Z1082 93),(R Z4818 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5770 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6876,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u16 Z364 16),Z4006,Z7641,(R u16 Z364 16)⟩,⟨Z1195,Z5138,Z1195,Z1195⟩,⟨(R u45 Z1873 45),Z6150,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2777,Z7039,Z2777,Z2777⟩⟩,⟨⟨Z557,(R Z4254 u84 84),(R Z7770 u104 104),Z557⟩,⟨Z1356,(R Z5316 u84 84),Z1356,Z1356⟩,⟨(R u109 Z2122 109),Z6498,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3180 u64 64),Z7227,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3545,(R Z7369 u64 64),(R u1 Z101 1)⟩,⟨Z907,(R (R Z4694 u56 56) u120 120),Z907,Z907⟩,⟨(R u29 Z1505 29),(R (R Z5577 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z6812,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z290,Z3763,Z7554,Z290⟩,⟨Z1124,(R (R Z4855 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1749,Z5845,Z1749,Z1749⟩,⟨(R u113 Z2557 113),Z6949,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z402 u104 104),Z4123,Z7675,(R Z402 u104 104)⟩,⟨Z1218,(R (R Z5179 u56 56) u120 120),Z1218,Z1218⟩,⟨Z1948,Z6246,Z1948,Z1948⟩,⟨(R u127 Z2831 127),Z7093,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u12 Z579 12),Z4318,(R Z7810 u104 104),(R u12 Z579 12)⟩,⟨Z1390,(R (R (R Z5348 u56 56) u84 84) u120 120),Z1390,Z1390⟩,⟨Z2171,(R Z6610 u104 104),Z2171,Z2171⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7251,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,(R Z7282 u64 64),(R u65 Z19 65)⟩,⟨(R Z719 u80 80),Z4443,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1414,Z5422,Z1414,Z1414⟩,⟨(R u108 Z2222 108),Z6718,(R u108 Z2222 108),(R u108 Z2222 108)⟩⟩,⟨⟨(R u12 Z159 12),Z3615,Z7496,(R u12 Z159 12)⟩,⟨(R Z986 u84 84),(R Z4768 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1565 29),(R (R Z5648 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6835,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z322,Z3830,(R Z7580 u104 104),Z322⟩,⟨Z1147,Z5068,Z1147,Z1147⟩,⟨(R Z1812 u103 103),Z6014,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2615 113),(R Z6984 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z471 12),Z4172,(R Z7708 u104 104),(R u12 Z471 12)⟩,⟨(R u93 Z1286 93),Z5238,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1987,Z6378,Z1987,Z1987⟩,⟨(R Z2994 u124 124),(R Z7144 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3388,(R Z7319 u64 64),(R u1 Z36 1)⟩,⟨(R u16 Z780 16),Z4547,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1440,Z5475,Z1440,Z1440⟩,⟨(R u45 Z2298 45),Z6758,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3677,Z7516,(R u65 Z227 65)⟩,⟨Z1004,(R (R Z4791 u84 84) u103 103),Z1004,Z1004⟩,⟨Z1639,Z5723,Z1639,Z1639⟩,⟨(R u113 Z2511 113),(R Z6857 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3879,Z7620,(R Z352 u103 103)⟩,⟨Z1177,Z5089,Z1177,Z1177⟩,⟨(R u108 Z1846 108),Z6090,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2713 113),(R Z7008 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z513 12),Z4219,Z7738,(R u12 Z513 12)⟩,⟨Z1342,(R (R Z5273 u56 56) u120 120),Z1342,Z1342⟩,⟨(R Z2051 u56 56),Z6450,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R Z3049 u124 124),Z7203,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,Z7351,(R u65 Z68 65)⟩,⟨(R u16 (R u12 Z796 12) 16),(R Z4623 u103 103),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u93 Z1487 93),(R Z5543 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z6794,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z275,Z3722,Z7535,Z275⟩,⟨Z1101,Z4829,Z1101,Z1101⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5784 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),Z6887,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u16 Z368 16),Z4016,Z7647,(R u16 Z368 16)⟩,⟨Z1199,Z5142,Z1199,Z1199⟩,⟨(R Z1920 u103 103),Z6178,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2782 u120 120),Z7057,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4276 u84 84),(R (R Z7775 u64 64) u104 104),(R Z561 u76 76)⟩,⟨Z1360,(R Z5320 u84 84),Z1360,Z1360⟩,⟨Z2144,Z6518,Z2144,Z2144⟩,⟨Z3195,Z7232,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3551,(R (R Z7376 u64 64) u104 104),(R u65 Z115 65)⟩,⟨(R Z930 u84 84),Z4704,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1509 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),(R Z6817 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z294,Z3793,Z7559,Z294⟩,⟨Z1131,(R Z4868 u103 103),Z1131,Z1131⟩,⟨Z1756,(R (R Z5864 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u49 Z2577 49),Z6954,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z406,Z4130,Z7683,Z406⟩,⟨(R Z1226 u56 56),(R Z5193 u84 84),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1960,(R Z6262 u104 104),Z1960,Z1960⟩,⟨(R u113 Z2921 113),(R Z7099 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4336,(R (R Z7817 u64 64) u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1394,(R Z5366 u84 84),Z1394,Z1394⟩,⟨(R u108 Z2177 108),(R (R Z6625 u64 64) u104 104),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7257 u104 104),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R Z7291 u64 64),(R u65 Z23 65)⟩,⟨Z724,Z4487,Z724,Z724⟩,⟨(R u60 Z1420 60),Z5434,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2231,Z6726,Z2231,Z2231⟩⟩,⟨⟨Z180,Z3633,Z7502,Z180⟩,⟨Z992,Z4773,Z992,Z992⟩,⟨(R u93 Z1582 93),(R (R Z5668 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u108 Z2473 108),(R Z6840 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z328,Z3860,(R Z7587 u64 64),Z328⟩,⟨Z1158,(R Z5074 u84 84),Z1158,Z1158⟩,⟨(R Z1817 u103 103),Z6034,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u60 Z2642 60),Z6989,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z491,Z4182,Z7719,Z491⟩,⟨Z1307,(R (R Z5243 u56 56) u120 120),Z1307,Z1307⟩,⟨Z1996,(R Z6398 u64 64),Z1996,Z1996⟩,⟨(R Z2998 u124 124),Z7158,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3434,(R Z7331 u64 64),(R u1 Z40 1)⟩,⟨(R u16 (R u12 Z784 12) 16),(R (R Z4576 u56 56) u120 120),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z5484 u56 56) u103 103) u120 120),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2313 109),(R Z6763 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z244,Z3688,Z7520,Z244⟩,⟨Z1008,Z4801,Z1008,Z1008⟩,⟨Z1647,(R (R Z5734 u56 56) u120 120),Z1647,Z1647⟩,⟨(R u113 Z2515 113),(R Z6861 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z356,Z3980,(R Z7626 u64 64),Z356⟩,⟨Z1181,(R (R Z5098 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u108 Z1853 108),Z6114,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2726 113),(R Z7014 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z528,Z4227,(R Z7745 u104 104),Z528⟩,⟨Z1347,(R Z5286 u103 103),Z1347,Z1347⟩,⟨(R Z2056 u56 56),(R Z6462 u104 104),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u60 Z3067 60),(R Z7207 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨Z87,Z3506,Z7356,Z87⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),(R Z5551 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z6800,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z282,Z3737,(R Z7540 u104 104),Z282⟩,⟨Z1111,Z4838,Z1111,Z1111⟩,⟨Z1723,(R (R Z5807 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2549 113),Z6903,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z372,Z4027,Z7655,Z372⟩,⟨Z1203,Z5148,Z1203,Z1203⟩,⟨Z1935,Z6194,Z1935,Z1935⟩,⟨(R Z2786 u120 120),Z7084,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R (R Z4284 u84 84) u103 103),Z7788,(R u16 (R u12 Z566 12) 16)⟩,⟨Z1380,(R Z5331 u84 84),Z1380,Z1380⟩,⟨(R Z2157 u44 44),Z6550,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3207 u125 125),Z7242,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3574,Z7388,(R u65 Z125 65)⟩,⟨Z934,Z4751,Z934,Z934⟩,⟨(R u93 Z1529 93),Z5606,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2382,(R Z6821 u104 104),Z2382,Z2382⟩⟩,⟨⟨Z298,Z3800,Z7567,Z298⟩,⟨Z1135,(R (R (R Z4879 u56 56) u103 103) u120 120),Z1135,Z1135⟩,⟨Z1761,Z5958,Z1761,Z1761⟩,⟨(R u49 Z2587 49),(R Z6958 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4138,Z7691,(R u1 Z420 1)⟩,⟨Z1235,(R Z5199 u84 84),Z1235,Z1235⟩,⟨Z1970,Z6282,Z1970,Z1970⟩,⟨(R u113 Z2934 113),Z7107,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4352,(R Z7839 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1401,(R Z5373 u84 84),Z1401,Z1401⟩,⟨Z2182,Z6658,Z2182,Z2182⟩,⟨Z3306,Z7262,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3370,Z7310,(R u65 Z27 65)⟩,⟨Z768,(R Z4524 u103 103),Z768,Z768⟩,⟨(R u12 Z1425 12),Z5455,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u108 Z2270 108),Z6737,(R u108 Z2270 108),(R u108 Z2270 108)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3642,Z7507,(R (R Z191 u76 76) u84 84)⟩,⟨Z996,(R (R Z4780 u56 56) u120 120),Z996,Z996⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5694 u56 56) u120 120),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2494 49),Z6845,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z334,Z3866,(R Z7597 u104 104),Z334⟩,⟨Z1167,(R Z5078 u84 84),Z1167,Z1167⟩,⟨Z1822,Z6054,Z1822,Z1822⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z6993 u104 104),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z504,(R Z4192 u84 84),Z7725,Z504⟩,⟨Z1327,(R (R Z5254 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2031,Z6414,Z2031,Z2031⟩,⟨(R u60 Z3008 60),(R Z7166 u64 64),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,(R Z7342 u64 64),(R u1 Z44 1)⟩,⟨(R u16 (R u12 Z788 12) 16),Z4595,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u29 Z1471 29),(R (R Z5504 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2319 109),Z6770,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z261,Z3707,Z7525,Z261⟩,⟨(R u29 Z1056 29),Z4806,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1656 u80 80),(R (R Z5743 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2519 113),Z6871,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z360,Z3990,Z7637,Z360⟩,⟨Z1190,(R (R Z5123 u56 56) u120 120),Z1190,Z1190⟩,⟨Z1860,Z6130,Z1860,Z1860⟩,⟨Z2754,Z7028,Z2754,Z2754⟩⟩,⟨⟨Z551,(R (R Z4238 u56 56) u120 120),(R Z7758 u64 64),Z551⟩,⟨Z1352,(R (R Z5299 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u109 Z2110 109),Z6482,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7216,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,(R Z7362 u104 104),(R u1 Z91 1)⟩,⟨Z883,Z4667,Z883,Z883⟩,⟨Z1500,(R Z5561 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2339 45),(R Z6805 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z286,Z3758,(R Z7544 u104 104),Z286⟩,⟨Z1117,Z4850,Z1117,Z1117⟩,⟨Z1734,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1734,Z1734⟩,⟨(R u113 Z2553 113),(R Z6931 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z385,(R (R Z4035 u56 56) u120 120),(R Z7664 u104 104),Z385⟩,⟨Z1209,(R (R Z5161 u56 56) u120 120),Z1209,Z1209⟩,⟨Z1942,Z6214,Z1942,Z1942⟩,⟨(R Z2810 u56 56),Z7089,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (R (R Z4298 u56 56) u84 84) u120 120),(R Z7805 u104 104),(R u16 (R u12 Z571 12) 16)⟩,⟨Z1384,(R Z5342 u84 84),Z1384,Z1384⟩,⟨(R u108 Z2164 108),Z6582,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3243 127),Z7246,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3579,(R Z7396 u64 64),(R u65 Z129 65)⟩,⟨Z959,Z4756,Z959,Z959⟩,⟨(R u93 Z1533 93),Z5615,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2393 45),Z6826,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z309,Z3813,Z7572,Z309⟩,⟨Z1139,(R (R Z4894 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1770,Z5978,Z1770,Z1770⟩,⟨(R u49 Z2591 49),(R Z6970 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4156,(R Z7696 u64 64),(R u65 Z441 65)⟩,⟨(R (R Z1250 u84 84) u120 120),Z5211,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R Z1974 u104 104),Z6358,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u60 Z2958 60),Z7112,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4362,(R Z7845 u64 64),(R u16 Z682 16)⟩,⟨Z1406,(R (R Z5382 u84 84) u103 103),Z1406,Z1406⟩,⟨(R Z2211 u44 44),Z6674,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3319,(R Z7267 u104 104),Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39581 ok39581)
