import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s34196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490133) (lf 57349) (lf 57349)) (node (lf 7315234829) (lf 123158993305676) (lf 7315234829) (lf 7315234829)) (node (lf 8560262142083443753096) (lf 1130531060959739942) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507057873069) (lf 8560226090190170095654) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2885804043) (lf 11275624488) (lf 2885804043) (lf 2885804043)) (node (lf 93091568025198314593222676) (lf 6715398561528040243240) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132506252353741) (lf 7674521149379438624776) (lf 132506252353741) (lf 132506252353741)) (node (lf 1153054011731837160) (lf 1108013066178445416) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 963870386419851410) (lf 1144009973803499566) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 532537) (lf 1080959575597416494) (lf 532537) (lf 532537)) (node (lf 1843421) (lf 1062968268711362572) (lf 1843421) (lf 1843421)) (lf 2056427)) (node (node (lf 100617059377319) (lf 117659019165736) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325175) (lf 1130531058946473992) (lf 17114325175) (lf 17114325175)) (node (lf 15638241477) (lf 7231862349700968775702) (lf 15638241477) (lf 15638241477)) (lf 3211535))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 3154436111) (lf 138554572243056) (lf 3154436111) (lf 3154436111)) (node (lf 100344827939109294114947084) (lf 1130517868833275972) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855504637150434525356) (lf 8707746009480191049784) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552835717) (lf 15033172035) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002839869819446395028) (lf 7896125290236420390952) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1540282755446358038) (lf 8560117987306438590472) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 8389566549) (lf 9076897092324469669996) (lf 8389566549) (lf 8389566549))) (node (node (lf 1302559) (lf 1008911876090257472) (lf 1302559) (lf 1302559)) (node (lf 516123) (lf 7527136373262611120182) (lf 516123) (lf 516123)) (node (lf 14967038111) (lf 1153011674090078222) (lf 14967038111) (lf 14967038111)) (lf 69826975227967)) (node (node (lf 22542605918217) (lf 139649520484396) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 1130485979371716622) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 1153029266813255702) (lf 16040927463) (lf 16040927463)) (lf 3309861))) (node (node (node (lf 11074183301) (lf 3162479) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664227982) (lf 9297969747952281223198) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854109071898132620) (lf 1130538760359821392) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114734831) (lf 1153052358839484472) (lf 17114734831) (lf 17114734831))) (node (node (lf 783713206178758790) (lf 918823944785068062) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015777091751) (lf 8855247897879028072492) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866687688) (lf 1108004264716713992) (lf 123159866687688) (lf 123159866687688)) (lf 8523800631)) (node (node (lf 303139) (lf 1135024762163740739) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 9298077853035035983936) (lf 4362575917) (lf 4362575917)) (node (lf 15101272273) (lf 1153052356020912142) (lf 15101272273) (lf 15101272273)) (lf 141304358904033)) (node (node (lf 7046766601) (lf 12080283700) (lf 7046766601) (lf 7046766601)) (node (lf 1646727) (lf 1130511268542185492) (lf 1646727) (lf 1646727)) (node (lf 108807456308923179341512744) (lf 7231871364596804927524) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408183))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 8855355976573503766558) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 140754334613612) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211049) (lf 1071975472529522768) (lf 7584211049) (lf 7584211049))) (node (node (lf 2080563219) (lf 864785697394393132) (lf 2080563219) (lf 2080563219)) (node (lf 9076653868811560468630) (lf 1144008871808499756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 6125057699778824273932) (lf 1827027) (lf 1827027)) (lf 9372058511608756486326)) (node (node (lf 125906229469349) (lf 109961766567966) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592311) (lf 9372081008709192351820) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 8781532965983954173972) (lf 1925283) (lf 1925283)) (lf 3293443)) (node (node (lf 1044936279962468488) (lf 112163071557696) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14564270277) (lf 1130538756467507222) (lf 14564270277) (lf 14564270277)) (node (lf 16040960235) (lf 1071975469576732708) (lf 16040960235) (lf 16040960235)) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 130303739125901) (lf 14362001492) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 1130538757541249062) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091621) (lf 1044953871946678310) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 11677491246) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573477) (lf 9371729708147047514152) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 6789140484234552836104) (lf 16309215443) (lf 16309215443)) (node (lf 1153054011597586640) (lf 1108015265201700972) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 3825393685) (lf 1008905283517022260) (lf 3825393685) (lf 3825393685)) (node (lf 106115288719529) (lf 7084369478396991160372) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826911) (lf 7231790287708884205582) (lf 1826911) (lf 1826911)) (lf 14020088513050675216444)) (node (node (lf 127005875314855) (lf 139649252048936) (lf 127005875314855) (lf 127005875314855)) (node (lf 9371810785588483047582) (lf 1130538755527983112) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906676901) (lf 9002749780780306956310) (lf 15906676901) (lf 15906676901)) (lf 3408153))) (node (node (node (lf 2483134469) (lf 3195235) (lf 2483134469) (lf 2483134469)) (node (lf 61026049810447) (lf 6420241643651337650206) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886871749) (lf 1130531062973005892) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 8707800052675719594040) (lf 1957999) (lf 1957999))) (node (node (lf 25840603750411) (lf 16912769148) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339772698647) (lf 1134999473396285480) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415315) (lf 972885280778911752) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664576181) (lf 1153056760509939822) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960982613777399822) (lf 109956800512067) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564861) (lf 918834385179476022) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 972878684111699982) (lf 1843297) (lf 1843297)) (lf 14093884496544365527102)) (node (node (lf 7046766631) (lf 109962840309806) (lf 7046766631) (lf 7046766631)) (node (lf 97926681079912863791333380) (lf 1130511268139532302) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 9002947939163911618582) (lf 16577847527) (lf 16577847527)) (lf 3227943))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (node (lf 7583686701) (lf 819741999237611550) (lf 7583686701) (lf 7583686701)) (node (lf 1827025) (lf 138004682965102) (lf 1827025) (lf 1827025)) (node (lf 140203773485231) (lf 1153035866970128452) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161191059) (lf 1080950779504255006) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 9371765739143089799212) (lf 135802102669463) (lf 135802102669463)) (node (lf 15034163400) (lf 9076861008551869251592) (lf 15034163400) (lf 15034163400)) (lf 140204310421719)) (node (node (lf 1368227) (lf 1144037461594194016) (lf 1368227) (lf 1368227)) (node (lf 8389107757) (lf 9371909865326282195008) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 1153003977911222292) (lf 843877) (lf 843877)) (lf 141304224686273)) (node (node (lf 128104447402149) (lf 138550545711156) (lf 128104447402149) (lf 128104447402149)) (node (lf 1761415) (lf 1130534358286712852) (lf 1761415) (lf 1761415)) (node (lf 132506789388489) (lf 1153012775078117412) (lf 132506789388489) (lf 132506789388489)) (lf 3522875))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (node (lf 12282388627) (lf 1134993975838146590) (lf 12282388627) (lf 12282388627)) (node (lf 1513271052884082760) (lf 1130538762775740532) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 7584194641) (lf 8707908152260916215888) (lf 7584194641) (lf 7584194641))) (node (node (lf 5838921751) (lf 963864884029186092) (lf 5838921751) (lf 5838921751)) (node (lf 3825655861) (lf 7527091332868290822190) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 8560027917512914272268) (lf 2056403) (lf 2056403)) (lf 7852597305)) (node (node (lf 6641602578041397330052) (lf 123155906297886) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309039) (lf 1130480481410842632) (lf 4228309039) (lf 4228309039)) (node (lf 7315726437) (lf 8707800032884510294036) (lf 7315726437) (lf 7315726437)) (lf 3482023)) (node (node (lf 90068884478223274941366282) (lf 131954281152576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399305) (lf 1130511269615927332) (lf 14027399305) (lf 14027399305)) (node (lf 16040943787) (lf 1153049058962374692) (lf 16040943787) (lf 16040943787)) (lf 3375437)))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674276) (lf 17046683732) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772246155) (lf 138003206307896) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091565) (lf 8781713119864653971494) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155085) (lf 12885450816) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 810740297540993064) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 6789149491433807593480) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 140753864687732) (lf 16443662547) (lf 16443662547))) (node (node (lf 153935386165256) (lf 100066497560630) (lf 153935386165256) (lf 153935386165256)) (node (lf 101717040857256) (lf 918833285667848244) (lf 101717040857256) (lf 101717040857256)) (node (lf 8523604055) (lf 1153003977508569102) (lf 8523604055) (lf 8523604055)) (lf 141304224719069)) (node (node (lf 127005875298439) (lf 105564659515436) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197744825) (lf 1130511268005314572) (lf 141300197744825) (lf 141300197744825)) (node (lf 9003074085041038983332) (lf 7674674279463350894614) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408159))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971407) (lf 9371720695450234617886) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724033677) (lf 1130538759554515012) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503521126143666995246) (lf 1062968271664152632) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1215997190170861574) (lf 756694358199435294) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 65424633159703) (lf 7527055302971760164908) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 8560226073697495678984) (lf 135804250415255) (lf 135804250415255)) (lf 138554908754100)) (node (node (lf 14966579351) (lf 1144026466477916236) (lf 14966579351) (lf 14966579351)) (node (lf 1564851) (lf 8265105215404137693238) (lf 1564851) (lf 1564851)) (node (lf 193520556818512) (lf 8781587005880947834894) (lf 193520556818512) (lf 193520556818512)) (lf 9445881521099734106334)) (node (node (lf 3825541157) (lf 123156980039726) (lf 3825541157) (lf 3825541157)) (node (lf 112713432342661) (lf 1130533258372415502) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 1108004265656238102) (lf 16577781927) (lf 16577781927)) (lf 3178801))) (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (node (lf 4362444841) (lf 9371765731446508404766) (lf 4362444841) (lf 4362444841)) (node (lf 1958091) (lf 1130533264412213352) (lf 1958091) (lf 1958091)) (node (lf 16040911023) (lf 1108004268743245892) (lf 16040911023) (lf 16040911023))) (node (node (lf 945853788350218387) (lf 774711505823563816) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105015642742935) (lf 7527172396562072010796) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007711) (lf 6051171644292049518604) (lf 1007711) (lf 1007711)) (lf 140204310323383)) (node (node (lf 29140078370853) (lf 1144052854756982908) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980123837) (lf 963882476215369804) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 7231871355800711905300) (lf 1892581) (lf 1892581)) (lf 1157564759124345024)) (node (node (lf 101716168319113) (lf 112162400469046) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874309) (lf 1130504671606538262) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110461640) (lf 9076626836764408348708) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3440961))) (node (node (node (lf 92368171745412) (lf 3359103) (lf 92368171745412) (lf 92368171745412)) (node (lf 1482805) (lf 9298239963929923944478) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 6051171642093026263048) (lf 14027432137) (lf 14027432137)) (node (lf 141303419363565) (lf 9076861048134287851600) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118208171532435) (lf 1144008874291871788) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655849) (lf 9371765740242601426990) (lf 3825655849) (lf 3825655849)) (node (lf 6510321749) (lf 8707691942095406694412) (lf 6510321749) (lf 6510321749)) (lf 206716105719864)) (node (node (lf 8412526040113556504708) (lf 94569274638376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341871) (lf 1130493675550572552) (lf 8523341871) (lf 8523341871)) (node (lf 7852630117) (lf 1098997066267262996) (lf 7852630117) (lf 7852630117)) (lf 3211529)) (node (node (lf 11745452171) (lf 13422461000) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013061) (lf 1130534359360454692) (lf 119311039013061) (lf 119311039013061)) (node (lf 68726792478765) (lf 1153055656032239652) (lf 68726792478765) (lf 68726792478765)) (lf 3178833)))) (node (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 1062952877763625100) (lf 139652339056726) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388872717) (lf 1130537659237564472) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 1153055656166457382) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13758472331) (lf 1335380) (lf 13758472331) (lf 13758472331)) (node (lf 134702322458773) (lf 9371810772940340330536) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308434414017740820) (lf 1153012773199069192) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16309182643) (lf 1153052362060709992) (lf 16309182643) (lf 16309182643))) (node (node (lf 1810581) (lf 1080963977066709046) (lf 1810581) (lf 1810581)) (node (lf 499763) (lf 1135006070466052148) (lf 499763) (lf 499763)) (node (lf 1843423) (lf 8560027918612425900046) (lf 1843423) (lf 1843423)) (lf 9445872513900345000124)) (node (node (lf 8486322024707295297670) (lf 117659287601196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 1130533258238197772) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1153022669743390742) (lf 7047274535) (lf 7047274535)) (lf 3178789))) (node (node (node (lf 13221568645) (lf 3178861) (lf 13221568645) (lf 13221568645)) (node (lf 855780147877691534) (lf 783713202218582046) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886822541) (lf 1130531063778312272) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192090799) (lf 140751985377336) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96217938911367) (lf 810734798842003486) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104703966975552176150) (lf 9371729710346070769708) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16577716439) (lf 1044953869933412360) (lf 16577716439) (lf 16577716439)) (lf 2023543)) (node (node (lf 1843359) (lf 138549404860500) (lf 1843359) (lf 1843359)) (node (lf 2056371) (lf 9372080996614564446262) (lf 2056371) (lf 2056371)) (node (lf 141302345474265) (lf 1098997065864609806) (lf 141302345474265) (lf 141302345474265)) (lf 9408965512754617893054)) (node (node (lf 57728185999397) (lf 100067638165556) (lf 57728185999397) (lf 57728185999397)) (node (lf 125357748953220) (lf 140754333843470) (lf 125357748953220) (lf 125357748953220)) (node (lf 7584161893) (lf 9076861016248450646038) (lf 7584161893) (lf 7584161893)) (lf 3391797))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 1369155862459154472) (lf 9298059819944828796958) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1958031) (lf 140754334580840) (lf 1958031) (lf 1958031)) (node (lf 62129856946281) (lf 1153051260133146692) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147925139) (lf 1144006675268616232) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 918828887621337132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827037) (lf 7674512144379207122956) (lf 1827037) (lf 1827037)) (lf 1144050111280365750)) (node (node (lf 99517413531813) (lf 95668115193886) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548461) (lf 8855401037858544992332) (lf 1548461) (lf 1548461)) (node (lf 1925351) (lf 1153022669609173012) (lf 1925351) (lf 1925351)) (lf 1157563658807279808)) (node (node (lf 828755251310133384) (lf 131953610063926) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1477237857751474244) (lf 1130531059885998102) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 1080992019110232232) (lf 1153029267752779812) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3178821))) (node (node (node (lf 109962438189190) (lf 3506559) (lf 109962438189190) (lf 109962438189190)) (node (lf 64324987297813) (lf 6641602578033813061672) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948553) (lf 1152999579059339272) (lf 16174948553) (lf 16174948553)) (node (lf 141303419347177) (lf 1153055658985029712) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118209782210711) (lf 900815587818102830) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543157) (lf 9371846805035894243374) (lf 4362543157) (lf 4362543157)) (node (lf 8389369941) (lf 972891878117212172) (lf 8389369941) (lf 8389369941)) (lf 1007723)) (node (node (lf 88859811120685952419553314) (lf 105564391079976) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575583) (lf 1130511267736879112) (lf 12953575583) (lf 12953575583)) (node (lf 7852564517) (lf 1153049057888632852) (lf 7852564517) (lf 7852564517)) (lf 3178765)) (node (node (lf 1417261) (lf 138551887888456) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 1130504672680280102) (lf 128107668971721) (lf 128107668971721)) (node (lf 68726792233005) (lf 1153022670817132582) (lf 68726792233005) (lf 68726792233005)) (lf 3342673))))) (node (node (node (node (node (lf 90117) (lf 3539285) (lf 90117) (lf 90117)) (node (lf 59926403915789) (lf 131955086458956) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 1130533259983028262) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 8707800042780114944038) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9597722763) (lf 11544059948) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740197) (lf 7379481348182792060968) (lf 101716973740197) (lf 101716973740197)) (node (lf 1080987069898653896) (lf 972859992011096072) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1085498367919587536) (lf 140753059381352) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 963870385950048390) (lf 900818886352986164) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 466985) (lf 1135002771931168814) (lf 466985) (lf 466985)) (node (lf 16980353229) (lf 1098997065730392076) (lf 16980353229) (lf 16980353229)) (lf 2072701)) (node (node (lf 96218610196615) (lf 123156577386536) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819226783) (lf 1130533257969762312) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 972867689532129302) (lf 15638241445) (lf 15638241445)) (lf 3244303))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 7449468967) (lf 139654083887216) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082885) (lf 118760409694235) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007368015970476) (lf 1153029269094957112) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13758734477) (lf 16107462768) (lf 13758734477) (lf 13758734477)) (node (lf 9002857884217955877012) (lf 8855355982071061905448) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672278) (lf 9076626821371245559816) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566517) (lf 1153055660864077932) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551816850382935736334) (lf 1080969474624847936) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1007679) (lf 864791189650931766) (lf 1007679) (lf 1007679)) (node (lf 2089183) (lf 7674593210272011567118) (lf 2089183) (lf 2089183)) (lf 14093884496544902529118)) (node (node (lf 57727112241189) (lf 98967723868206) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336097181701) (lf 1130493675953225742) (lf 42336097181701) (lf 42336097181701)) (node (lf 16577798375) (lf 972891878788300822) (lf 16577798375) (lf 16577798375)) (lf 3326245))) (node (node (node (lf 13221666949) (lf 3211631) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 9371756724247253647390) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 140754334384208) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735727) (lf 1153055657374416952) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1543675923) (lf 86867056287774) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 9297969755648862617644) (lf 105015777091735) (lf 105015777091735)) (node (lf 15034163414) (lf 140751984984072) (lf 15034163414) (lf 15034163414)) (lf 7986667575)) (node (node (lf 319523) (lf 1144031961552699459) (lf 319523) (lf 319523)) (node (lf 8389140541) (lf 9371864829330008408128) (lf 8389140541) (lf 8389140541)) (node (lf 17248821465) (lf 1153056754067488782) (lf 17248821465) (lf 17248821465)) (lf 141304358904001)) (node (node (lf 57728185999369) (lf 117659824472116) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503909065) (lf 138003206012948) (lf 15503909065) (lf 15503909065)) (node (lf 132506789404873) (lf 972868789983297572) (lf 132506789404873) (lf 132506789404873)) (lf 3424567))) (node (node (node (lf 1171591) (lf 3375485) (lf 1171591) (lf 1171591)) (node (lf 12282405043) (lf 9298077834343338311710) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 1130537662861443182) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211025) (lf 1098997070293794896) (lf 7584211025) (lf 7584211025))) (node (node (lf 2080563207) (lf 900814488306475052) (lf 2080563207) (lf 2080563207)) (node (lf 1515577) (lf 9372080991117006307372) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 6789140486433576091660) (lf 1827019) (lf 1827019)) (lf 7986913385)) (node (node (lf 125905424130181) (lf 112160789856286) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592303) (lf 1144046255204073556) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 1153029266679037972) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 1044936279962452104) (lf 12885590080) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15638012101) (lf 140754333909014) (lf 15638012101) (lf 15638012101)) (node (lf 15906726091) (lf 1098997067341004836) (lf 15906726091) (lf 15906726091)) (lf 3375433)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 130304812884133) (lf 15033172052) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 140754334040102) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823949) (lf 1071975469710950438) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624270987) (lf 12080930868) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573461) (lf 6715425583125804515368) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 972867688592605192) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 140753327816812) (lf 7986913395) (lf 7986913395))) (node (node (lf 3825393673) (lf 1080962877555081268) (lf 3825393673) (lf 3825393673)) (node (lf 106115288703145) (lf 7527136372163099492404) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510338135) (lf 7674512145478718750734) (lf 6510338135) (lf 6510338135)) (lf 14020088513050138345532)) (node (node (lf 100617059360903) (lf 95669054717996) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 140754333794312) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 9076536757075279380502) (lf 16443547845) (lf 16443547845)) (lf 3424537))) (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 6715389548831227346974) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 1130533261996294212) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574827) (lf 9002947957855609290808) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1215988393071165446) (lf 16912449603) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 65424767508519) (lf 9372080988917983051816) (lf 65424767508519) (lf 65424767508519)) (node (lf 14967054551) (lf 8707745983091911983112) (lf 14967054551) (lf 14967054551)) (lf 139104664461493)) (node (node (lf 86441664369572064459407374) (lf 1135017065582231619) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548467) (lf 9298077847537477845046) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348688) (lf 1153029266276384782) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 115457101795695841518534718)) (node (node (lf 31338833174537) (lf 112161863598126) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 1130517865209397262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958119) (lf 1153035863883120662) (lf 1958119) (lf 1958119)) (lf 3309863))) (node (node (node (lf 1006706695) (lf 3457393) (lf 1006706695) (lf 1006706695)) (node (lf 4362461225) (lf 8264961087021922041886) (lf 4362461225) (lf 4362461225)) (node (lf 1958097) (lf 138005085618292) (lf 1958097) (lf 1958097)) (node (lf 16040943791) (lf 1044953873959944260) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 1134996726899245086) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 7527136367765052981292) (lf 100617327796375) (lf 100617327796375)) (node (lf 778333) (lf 1153051256106614792) (lf 778333) (lf 778333)) (lf 140204310421687)) (node (node (lf 1400995) (lf 1135039058432458864) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 9372081002112122585152) (lf 12953559221) (lf 12953559221)) (node (lf 876645) (lf 7231862348601457147924) (lf 876645) (lf 876645)) (lf 141304224555201)) (node (node (lf 101716168335497) (lf 139650057355316) (lf 101716168335497) (lf 101716168335497)) (node (lf 1892487) (lf 1130537656821645332) (lf 1892487) (lf 1892487)) (node (lf 132506789388457) (lf 972878685588095012) (lf 132506789388457) (lf 132506789388457)) (lf 3350935))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (node (lf 16308953267) (lf 1144001175227105310) (lf 16308953267) (lf 16308953267)) (node (lf 1513271053890756684) (lf 140754334679156) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 7584161873) (lf 8781695128555888640080) (lf 7584161873) (lf 7584161873))) (node (node (lf 30238650327047) (lf 1008900885470511148) (lf 30238650327047) (lf 30238650327047)) (node (lf 3825655861) (lf 819750795330633774) (lf 3825655861) (lf 3825655861)) (node (lf 2056395) (lf 7231952416195958210572) (lf 2056395) (lf 2056395)) (lf 206716105818216)) (node (node (lf 8412526040113757855906) (lf 131951999451166) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228309023) (lf 1130481580922486792) (lf 4228309023) (lf 4228309023)) (node (lf 7852597349) (lf 9076734914359372414996) (lf 7852597349) (lf 7852597349)) (lf 3547567)) (node (node (lf 11745468587) (lf 138551351017536) (lf 11745468587) (lf 11745468587)) (node (lf 15638143177) (lf 138003206144036) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023324234301610) (lf 9076861023945032040484) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391821)))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 1204359) (lf 1204359)) (node (lf 1062944631225090188) (lf 123159664394326) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 1130531062167699512) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 9076861025044543668262) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1207006482449645572) (lf 13422362691) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 134702591025317) (lf 9297969753449839362088) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879364) (lf 7674593206973476683784) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662515) (lf 140753998905462) (lf 16443662515) (lf 16443662515))) (node (node (lf 153935386148872) (lf 100061195821110) (lf 153935386148872) (lf 153935386148872)) (node (lf 105565532897448) (lf 7896125296833490157620) (lf 105565532897448) (lf 105565532897448)) (node (lf 6376054815) (lf 6125057700878335901710) (lf 6376054815) (lf 6376054815)) (lf 141304224653533)) (node (node (lf 8486322024707362447522) (lf 109962706092076) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17248559295) (lf 1130517865075179532) (lf 17248559295) (lf 17248559295)) (node (lf 1892455) (lf 972878684648570902) (lf 1892455) (lf 1892455)) (lf 3440927))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 105015105872015) (lf 6715398556030482104350) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323533) (lf 140754334285892) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584177088541540398) (lf 1071975470918910008) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 96217938911371) (lf 774708756708950046) (lf 96217938911371) (lf 96217938911371)) (node (lf 93694038668630720082395158) (lf 783720898799976492) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16577650899) (lf 8707800026287440527368) (lf 16577650899) (lf 16577650899)) (lf 134706416615604)) (node (node (lf 12819095695) (lf 117653516222531) (lf 12819095695) (lf 12819095695)) (node (lf 1564843) (lf 9371909859828724056118) (lf 1564843) (lf 1564843)) (node (lf 193520556802128) (lf 1153035863346249742) (lf 193520556802128) (lf 193520556802128)) (lf 9445881521099734106302)) (node (node (lf 2751766537) (lf 131953073193006) (lf 2751766537) (lf 2751766537)) (node (lf 125358017413317) (lf 1130534357884059662) (lf 125358017413317) (lf 125358017413317)) (node (lf 1892519) (lf 140751985098774) (lf 1892519) (lf 1892519)) (lf 3211569))) (node (node (node (lf 2617368583) (lf 3375481) (lf 2617368583) (lf 2617368583)) (node (lf 7583670313) (lf 7527136360068471586846) (lf 7583670313) (lf 7583670313)) (node (lf 1663119) (lf 1130534363923857512) (lf 1663119) (lf 1663119)) (node (lf 17114718383) (lf 140751985475652) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220629) (lf 783718705078321192) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 8855337969871575646252) (lf 135802505322663) (lf 135802505322663)) (node (lf 778267) (lf 6051198665889813790732) (lf 778267) (lf 778267)) (lf 140204310192311)) (node (node (lf 88255274378863047984037892) (lf 1144052852273938499) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685058221) (lf 1080976068271833164) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 7674593213570546450452) (lf 1925349) (lf 1925349)) (lf 1157564759124213952)) (node (node (lf 128105521160357) (lf 12214501430) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120437257) (lf 1130511268676403222) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461608) (lf 1153022670682914852) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3506497))) (node (node (node (lf 109960357789828) (lf 3383707) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339638464533) (lf 9372026940224896368670) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206733) (lf 6124958618387998687240) (lf 15101206733) (lf 15101206733)) (node (lf 132507192107217) (lf 1153051260938453072) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118209782145171) (lf 810743601377476654) (lf 118209782145171) (lf 118209782145171)) (node (lf 466999) (lf 7527136368864564609070) (lf 466999) (lf 466999)) (node (lf 6510321741) (lf 1153022669072302092) (lf 6510321741) (lf 6510321741)) (lf 206715971502136)) (node (node (lf 1368103) (lf 95668786282536) (lf 1368103) (lf 1368103)) (node (lf 8523341855) (lf 1130494775062216712) (lf 8523341855) (lf 8523341855)) (node (lf 7315693637) (lf 1108004265522020372) (lf 7315693637) (lf 7315693637)) (lf 3227913)) (node (node (lf 15772016811) (lf 117661166649416) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906181) (lf 1130537657895387172) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930637) (lf 972878685722312742) (lf 68727060930637) (lf 68727060930637)) (lf 3211601)))) (node (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 131956428636256) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 1107986671322202139) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 7674728341350577111096) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552835723) (lf 688195) (lf 112711552835723) (lf 112711552835723)) (node (lf 6936804533563976614036) (lf 7527172394363048755240) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509764628) (lf 7231952413996934955016) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9224480056519836713138) (lf 1153055660595642472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1548429) (lf 1135007172595253302) (lf 1548429) (lf 1548429)) (node (lf 499739) (lf 1144013269855010868) (lf 499739) (lf 499739)) (node (lf 17114603743) (lf 8781388847497343172622) (lf 17114603743) (lf 17114603743)) (lf 9445872513899808129212)) (node (node (lf 1384489) (lf 123156845821996) (lf 1384489) (lf 1384489)) (node (lf 614467) (lf 1130534357749841932) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 7674728322658879438870) (lf 7986864231) (lf 7986864231)) (lf 3195173))) (node (node (node (lf 10000375941) (lf 3195245) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260774) (lf 9297942726354516951070) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898132676) (lf 1130533262801600592) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735783) (lf 9003074058645175894072) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671480967) (lf 819744752982736926) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407757334) (lf 7084360466799689891884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577650839) (lf 1062968268442927112) (lf 16577650839) (lf 16577650839)) (lf 8523800691)) (node (node (lf 15101075615) (lf 138546787287107) (lf 15101075615) (lf 15101075615)) (node (lf 2056363) (lf 918839882737614912) (lf 2056363) (lf 2056363)) (node (lf 15101305049) (lf 140751985033230) (lf 15101305049) (lf 15101305049)) (lf 141304359002353)) (node (node (lf 57727112224777) (lf 105565196386356) (lf 57727112224777) (lf 57727112224777)) (node (lf 125358017388676) (lf 1130493676355878932) (lf 125358017388676) (lf 125358017388676)) (node (lf 7584161865) (lf 1153052356557783062) (lf 7584161865) (lf 7584161865)) (lf 3424565))) (node (node (node (lf 11208302727) (lf 3506553) (lf 11208302727) (lf 11208302727)) (node (lf 1369155863667130408) (lf 9371846796239801221150) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1071978771065159822) (lf 1130534364192292972) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129856946257) (lf 1153052359644790852) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12147925125) (lf 783720904101576748) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925142) (lf 7896125292435443646508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 8559955859918876213260) (lf 1810643) (lf 1810643)) (lf 1144050111280234678)) (node (node (lf 95119098552453) (lf 98966650126366) (lf 95119098552453) (lf 95119098552453)) (node (lf 16980091053) (lf 9298122895628379537484) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 7674728321559367811092) (lf 1990887) (lf 1990887)) (lf 3187075)) (node (node (lf 1044936279962468516) (lf 138550679928886) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1477237857281671176) (lf 1130533258909286422) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1080992018976014504) (lf 972891879727824932) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3195205))) (node (node (node (lf 109962438189188) (lf 3539327) (lf 109962438189188) (lf 109962438189188)) (node (lf 93089501971846011145191444) (lf 7084324435803647606824) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16175079633) (lf 7674512142180183867400) (lf 16175079633) (lf 16175079633)) (node (lf 141303419347153) (lf 1062977069904658536) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 118209782145159) (lf 963865983540813870) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825639465) (lf 918829987132964910) (lf 3825639465) (lf 3825639465)) (node (lf 8389369933) (lf 8707800028486463782924) (lf 8389369933) (lf 8389369933)) (lf 2072827)) (node (node (lf 88859811084653856798556166) (lf 109962437656616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114341567) (lf 1130517864806744072) (lf 17114341567) (lf 17114341567)) (node (lf 6778560549) (lf 9076861015148939018260) (lf 6778560549) (lf 6778560549)) (lf 3195149)) (node (node (lf 3020251173) (lf 139651399532616) (lf 3020251173) (lf 3020251173)) (node (lf 119311039013001) (lf 1130511269750145062) (lf 119311039013001) (lf 119311039013001)) (node (lf 110016382146554406048989228) (lf 972885282792177702) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375445))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 90119) (lf 90119)) (node (lf 95119232770189) (lf 138552156323916) (lf 95119232770189) (lf 95119232770189)) (node (lf 7181279307) (lf 1130534359494672422) (lf 7181279307) (lf 7181279307)) (node (lf 139104127639725) (lf 8781587019075087368230) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476770955) (lf 11543273516) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025331) (lf 7527055300772736909352) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 1153003977105915912) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837136) (lf 1071986468182671468) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 963870386419851398) (lf 98961684193332) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115288719541) (lf 1144009971320127534) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810637) (lf 140751985016844) (lf 1810637) (lf 1810637)) (lf 14020088513050675347548)) (node (node (lf 127005338443943) (lf 131952670539816) (lf 127005338443943) (lf 127005338443943)) (node (lf 17114325167) (lf 1130534357481406472) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 8560027923010472411158) (lf 16443613413) (lf 16443613413)) (lf 3277077))) (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (node (lf 7449468943) (lf 139654889193596) (lf 7449468943) (lf 7449468943)) (node (lf 130306155323595) (lf 118760410144836) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298226494919463764140) (lf 972891881070002232) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828891447050372) (lf 16107044931) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424645268) (lf 9298077839840896450600) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1540295950055694358) (lf 1153022668803866632) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 7852433461) (lf 1153056760375722092) (lf 7852433461) (lf 7852433461))) (node (node (lf 10551960965571011592206) (lf 1135012667535679552) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 417835) (lf 7896071254737473241142) (lf 417835) (lf 417835)) (node (lf 1826975) (lf 972868788506902542) (lf 1826975) (lf 1826975)) (lf 14093884496544902529086)) (node (node (lf 3825541159) (lf 100067235512366) (lf 3825541159) (lf 3825541159)) (node (lf 55531042086981) (lf 1130494775464869902) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908967) (lf 8707800033984021921814) (lf 1908967) (lf 1908967)) (lf 3162407))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (node (lf 3154485289) (lf 7084369466302363254814) (lf 3154485289) (lf 3154485289)) (node (lf 8707854109071898083468) (lf 138004280311912) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194287) (lf 972891881875308612) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659219) (lf 1008895937332641822) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 9371756731943835041836) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564376776) (lf 8707908112678497615880) (lf 14564376776) (lf 14564376776)) (lf 69826975031351)) (node (node (lf 352291) (lf 1135030262339436640) (lf 352291) (lf 352291)) (node (lf 4094074925) (lf 1135012667535818816) (lf 4094074925) (lf 4094074925)) (node (lf 17248821457) (lf 7674521155976508391444) (lf 17248821457) (lf 17248821457)) (lf 141304358772929)) (node (node (lf 101716168335525) (lf 123157382692916) (lf 101716168335525) (lf 101716168335525)) (node (lf 14430052487) (lf 1130531059751780372) (lf 14430052487) (lf 14430052487)) (node (lf 132506789404841) (lf 8560036937906308562980) (lf 132506789404841) (lf 132506789404841)) (lf 3359035))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 12148170899) (lf 9371864810638310735902) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 1130538762373087342) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 1108004269548552272) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3691241495) (lf 918828892922937388) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558581) (lf 7527082325669036064814) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056415) (lf 7231862344203410636812) (lf 2056415) (lf 2056415)) (lf 7986913337)) (node (node (lf 99517413499013) (lf 10603888670) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592287) (lf 1144052852273938516) (lf 4362592287) (lf 4362592287)) (node (lf 1089999768121016482) (lf 972891878654083092) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3416479)) (node (node (lf 1400875) (lf 117660629778496) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 1130494776941264932) (lf 13490495625) (lf 13490495625)) (node (lf 15906726059) (lf 1108004266595762212) (lf 15906726059) (lf 15906726059)) (lf 3408201)))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 16107044948) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 1130511270958104632) (lf 1925323) (lf 1925323)) (node (lf 132507057823917) (lf 140751985229862) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624500363) (lf 12215148598) (lf 13624500363) (lf 13624500363)) (node (lf 103916265447589) (lf 7084360464600666636328) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309182611) (lf 8560027915313891016712) (lf 16309182611) (lf 16309182611)) (node (lf 7986896979) (lf 140753462034542) (lf 7986896979) (lf 7986896979))) (node (node (lf 3825377289) (lf 1135006070465912884) (lf 3825377289) (lf 3825377289)) (node (lf 864792845495992488) (lf 864790090139303988) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8523620447) (lf 8559955861018387841038) (lf 8523620447) (lf 8523620447)) (lf 114852565098911132447113276)) (node (node (lf 127005875364007) (lf 98967589650476) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441187619047702584) (lf 1130493675819008012) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 9076545764274534137878) (lf 16443547813) (lf 16443547813)) (lf 3522841))) (node (node (node (lf 2483200005) (lf 3342691) (lf 2483200005) (lf 2483200005)) (node (lf 96218744414351) (lf 7527046288075924013086) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510062301381) (lf 1130534361507938372) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574767) (lf 1153035866164822072) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1215997189164187654) (lf 17046986878) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 65424767508503) (lf 6715398563727063498796) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577667287) (lf 1153029265873731592) (lf 16577667287) (lf 16577667287)) (lf 138554908754148)) (node (node (lf 10671546511) (lf 1144024264971190339) (lf 10671546511) (lf 10671546511)) (node (lf 1548459) (lf 1135007169977679926) (lf 1548459) (lf 1548459)) (node (lf 193520556818524) (lf 972891878251429902) (lf 193520556818524) (lf 193520556818524)) (lf 141304358953199)) (node (node (lf 57728185999399) (lf 11677630510) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 138003205963790) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 1044953870872936470) (lf 16040911015) (lf 16040911015)) (lf 3326247))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (node (lf 7583686697) (lf 8855256897381701435422) (lf 7583686697) (lf 7583686697)) (node (lf 1712271) (lf 138005219836022) (lf 1712271) (lf 1712271)) (node (lf 17114718439) (lf 1062968272469459012) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 1134993975838007326) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 864785692092792876) (lf 135801968418983) (lf 135801968418983)) (node (lf 761939) (lf 1153052355618258952) (lf 761939) (lf 761939)) (lf 135805995245751)) (node (node (lf 1466531) (lf 1144046257687216240) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 1135017065582329928) (lf 12953559213) (lf 12953559213)) (node (lf 876647) (lf 8560027921910960783380) (lf 876647) (lf 876647)) (lf 141303419248833)) (node (node (lf 128105521160359) (lf 105565330604086) (lf 128105521160359) (lf 128105521160359)) (node (lf 126458200129670) (lf 140754333892628) (lf 126458200129670) (lf 126458200129670)) (node (lf 128108474212521) (lf 8560118002699601379364) (lf 128108474212521) (lf 128108474212521)) (lf 3375425))) (node (node (node (lf 4899282953) (lf 3506557) (lf 4899282953) (lf 4899282953)) (node (lf 16308920467) (lf 8265105202209998159902) (lf 16308920467) (lf 16308920467)) (node (lf 1513271053890756680) (lf 140754334695542) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13577312605488510992464) (lf 1153049061915164752) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 47832447049751) (lf 1080958479508570156) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543159) (lf 8855256906177794457646) (lf 4362543159) (lf 4362543159)) (node (lf 1126021967398977738) (lf 7674674273965792755724) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 206716105818168)) (node (node (lf 8412490009117514285188) (lf 138549069316126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341879) (lf 1130484879457419272) (lf 8523341879) (lf 8523341879)) (node (lf 7047258181) (lf 1153035863748902932) (lf 7047258181) (lf 7047258181)) (lf 3383707)) (node (node (lf 11611234443) (lf 139650862661696) (lf 11611234443) (lf 11611234443)) (node (lf 14564270217) (lf 1130531060825522212) (lf 14564270217) (lf 14564270217)) (node (lf 1941613) (lf 1153051257985663012) (lf 1941613) (lf 1941613)) (lf 3457357)))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 1062952877763674252) (lf 131955757547606) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551710789) (lf 1130533261190987832) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 1153051258119880742) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9887797121270128132100) (lf 13691543628) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702591025301) (lf 7379517376979811090472) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544200348022960848916) (lf 972868788104249352) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880275) (lf 8781713156148537688168) (lf 16577880275) (lf 16577880275))) (node (node (lf 253979) (lf 963870381587324982) (lf 253979) (lf 253979)) (node (lf 105565532881064) (lf 8855355988668131672116) (lf 105565532881064) (lf 105565532881064)) (node (lf 8523603999) (lf 7231862345302922264590) (lf 8523603999) (lf 8523603999)) (lf 9445872513900345131228)) (node (node (lf 8486285992611741450374) (lf 112161729380396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248559289) (lf 138003205947404) (lf 17248559289) (lf 17248559289)) (node (lf 7449944167) (lf 9002839852772854530070) (lf 7449944167) (lf 7449944167)) (lf 3490079))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (node (lf 131404458746023) (lf 7379481342685233922078) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306960629957) (lf 118761215098907) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203907735787) (lf 1098997068683182136) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671480971) (lf 774706001822973982) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407855654) (lf 8855220876281263800364) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134423) (lf 9002947931467330224136) (lf 14430134423) (lf 14430134423)) (lf 1135041812513980596)) (node (node (lf 999903581552427150) (lf 123156241842260) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 2056383) (lf 9298167919530025418806) (lf 2056383) (lf 2056383)) (node (lf 15101321433) (lf 1044953870336065550) (lf 15101321433) (lf 15101321433)) (lf 9445881521099733975230)) (node (node (lf 7046766629) (lf 138550143057966) (lf 7046766629) (lf 7046766629)) (node (lf 112163609419908) (lf 1130537656418992142) (lf 112163609419908) (lf 112163609419908)) (node (lf 1908841) (lf 8707908120375079010326) (lf 1908841) (lf 1908841)) (lf 3244337))) (node (node (node (lf 2617434119) (lf 3408249) (lf 2617434119) (lf 2617434119)) (node (lf 7583834157) (lf 864777995511398430) (lf 7583834157) (lf 7583834157)) (node (lf 1958111) (lf 1130537662458789992) (lf 1958111) (lf 1958111)) (node (lf 9372026984762366017710) (lf 1153049061109858372) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5704687637) (lf 819747502097350696) (lf 5704687637) (lf 5704687637)) (node (lf 135801968320663) (lf 9298059827641410191404) (lf 135801968320663) (lf 135801968320663)) (node (lf 680011) (lf 6124985642184786214924) (lf 680011) (lf 680011)) (lf 135805189939383)) (node (node (lf 88255274414891845003001860) (lf 92369580261406) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548469) (lf 1135019264605585484) (lf 1548469) (lf 1548469)) (node (lf 1990885) (lf 7674674278363839266836) (lf 1990885) (lf 1990885)) (lf 9482770506746634698944)) (node (node (lf 128104447385737) (lf 117659958689846) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 1130517865746268182) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855486620552901755048) (lf 972885282657959972) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522881))) (node (node (node (lf 900812293645844612) (lf 3408255) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64325255864357) (lf 9372080983420424912926) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948557) (lf 8707502788712033533960) (lf 16174948557) (lf 16174948557)) (node (lf 141303419363561) (lf 9076870055333542608976) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 100615985488007) (lf 819750800632234030) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542185) (lf 7527172397661583638574) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389402717) (lf 972885281047347212) (lf 8389402717) (lf 8389402717)) (lf 1024123)) (node (node (lf 30239724216359) (lf 98967321215016) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575607) (lf 1130504670667014152) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 140751985082388) (lf 7315693605) (lf 7315693605)) (lf 3293449)) (node (node (lf 15771984011) (lf 123158724870216) (lf 15771984011) (lf 15771984011)) (node (lf 119310502109321) (lf 1130538757407031332) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930605) (lf 8560118003799113007142) (lf 68727060930605) (lf 68727060930605)) (lf 3244369)))) (node (node (node (node (lf 729663413244969092) (lf 3440993) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 3154468903) (lf 138553498501216) (lf 3154468903) (lf 3154468903)) (node (lf 59928551661581) (lf 1130538758749208632) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167116) (lf 972885284000137272) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11610988677) (lf 14362001475) (lf 11610988677) (lf 11610988677)) (node (lf 9002857885867424759972) (lf 8855337967672552390696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 7674674271766769500168) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 9076870070726705397868) (lf 2007157) (lf 2007157))) (node (node (lf 1810573) (lf 105558753960000) (lf 1810573) (lf 1810573)) (node (lf 1007677) (lf 9298239976024551850036) (lf 1007677) (lf 1007677)) (node (lf 1827031) (lf 9002749776382260445198) (lf 1827031) (lf 1827031)) (lf 9335178535360133824700)) (node (node (lf 2751782949) (lf 131952938975276) (lf 2751782949) (lf 2751782949)) (node (lf 680003) (lf 1130537656284774412) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 972885281718435862) (lf 7449927719) (lf 7449927719)) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 1071952929991475342) (lf 9371729702649489375262) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8117504253868195217548) (lf 1130534362313244752) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194343) (lf 9076861034940148318264) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222791) (lf 819741998096760862) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 7379508371979579588652) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 1071975467697684488) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8523800679)) (node (node (lf 1843393) (lf 139648916504660) (lf 1843393) (lf 1843393)) (node (lf 1126004373065187498) (lf 7896125303430559924288) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 17248821469) (lf 9076861011850404134926) (lf 17248821469) (lf 17248821469)) (lf 141304359002337)) (node (node (lf 3825541129) (lf 109963242962996) (lf 3825541129) (lf 3825541129)) (node (lf 1761481) (lf 1130494775867523092) (lf 1761481) (lf 1761481)) (node (lf 7584161833) (lf 1153056754604359702) (lf 7584161833) (lf 7584161833)) (lf 3522869))) (node (node (node (lf 1122439) (lf 3539321) (lf 1122439) (lf 1122439)) (node (lf 1369155863667114024) (lf 918821191039942686) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1712209) (lf 1130537662727225452) (lf 1712209) (lf 1712209)) (node (lf 7584211053) (lf 1044953874765250640) (lf 7584211053) (lf 7584211053))) (node (node (lf 98966046916740) (lf 810742501865848876) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076626847213796245654) (lf 9298077842039919706156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 8707529812508821061644) (lf 1810635) (lf 1810635)) (lf 1112522164304265398)) (node (node (lf 125905692598437) (lf 100066161770526) (lf 125905692598437) (lf 125905692598437)) (node (lf 2072765) (lf 9371909871923351961676) (lf 2072765) (lf 2072765)) (node (lf 1892515) (lf 8560172037099036901396) (lf 1892515) (lf 1892515)) (lf 3195139)) (node (node (lf 1044928033423917192) (lf 139650191573046) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1477237857751474184) (lf 1130534358420930582) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 7449976939) (lf 1153035864822644772) (lf 7449976939) (lf 7449976939)) (lf 3227973))) (node (node (node (lf 1138699) (lf 10940039198) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593337380) (lf 7379472340983537303592) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556937) (lf 972858892499451912) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419314385) (lf 1071984269159415912) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 819742003734659206) (lf 1008901984982138926) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 466997) (lf 8855355985369596788782) (lf 466997) (lf 466997)) (node (lf 15101305037) (lf 1153035863212032012) (lf 15101305037) (lf 15101305037)) (lf 2089211)) (node (node (lf 88859811120682653817520134) (lf 112161460944936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292335) (lf 118756382826504) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 1153055654958497812) (lf 15906709733) (lf 15906709733)) (lf 3244301)) (node (node (lf 3020201997) (lf 13690896460) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035209) (lf 1130517866820010022) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104396091627) (lf 1153029267886997542) (lf 139104396091627) (lf 139104396091627)) (lf 3391829))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 139651667968076) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679563) (lf 1130537658029604902) (lf 1679563) (lf 1679563)) (node (lf 130307900154029) (lf 1153035864956862502) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624254603) (lf 11678277678) (lf 13624254603) (lf 13624254603)) (node (lf 99517816152213) (lf 7895990182247599030312) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 6125057697579801018376) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731804368) (lf 1099008065946943596) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1543675913) (lf 963869282075697204) (lf 1543675913) (lf 1543675913)) (node (lf 101717107974313) (lf 9372080992216517935150) (lf 101717107974313) (lf 101717107974313)) (node (lf 2072797) (lf 9076861010750892507148) (lf 2072797) (lf 2072797)) (lf 14020088513050675347516)) (node (node (lf 100616656707719) (lf 138549740404776) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114325151) (lf 1130537656016338952) (lf 17114325151) (lf 17114325151)) (node (lf 15906676933) (lf 8781388851895389683734) (lf 15906676933) (lf 15906676933)) (lf 3375385))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 61026049810471) (lf 9371702681051725103134) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082829) (lf 138003206406212) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298240007367613317292) (lf 8560226100085774745656) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1171471) (lf 16912449571) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 9371864816135868874792) (lf 1499191) (lf 1499191)) (node (lf 14564384979) (lf 7674728314962298044424) (lf 14564384979) (lf 14564384979)) (node (lf 68727329169461) (lf 1153055660998295662) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551960982613777399830) (lf 1144019866924638272) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94905178124558540946620442) (lf 9298059833138968330294) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587295) (lf 1153012773601722382) (lf 17114587295) (lf 17114587295)) (lf 14093884496544902398014)) (node (node (lf 2751782921) (lf 105564793733166) (lf 2751782921) (lf 2751782921)) (node (lf 46734412128261) (lf 1130504671069667342) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 8781587010278994346006) (lf 15638257831) (lf 15638257831)) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4362461229) (lf 7527091324072197799966) (lf 4362461229) (lf 4362461229)) (node (lf 1712331) (lf 138004548747372) (lf 1712331) (lf 1712331)) (node (lf 17114718443) (lf 8707800059272789360708) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013707411) (lf 1008893184392585246) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 7527091331768779194412) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687688) (lf 1153049057083326472) (lf 123159866687688) (lf 123159866687688)) (lf 113039213249465437307715638)) (node (node (lf 1351843) (lf 1135030259721961539) (lf 1351843) (lf 1351843)) (node (lf 8389107765) (lf 1144019866924777536) (lf 8389107765) (lf 8389107765)) (node (lf 9445746397716005191888) (lf 972859992816402452) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 141304224686305)) (node (node (lf 92919941079177) (lf 131953475846196) (lf 92919941079177) (lf 92919941079177)) (node (lf 1892567) (lf 1130533258775068692) (lf 1892567) (lf 1892567)) (node (lf 128108608430249) (lf 9076545771971115532324) (lf 128108608430249) (lf 128108608430249)) (lf 3391803))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 16308936883) (lf 1080950779504394270) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078755400) (lf 140754334629998) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584194665) (lf 140751985573968) (lf 7584194665) (lf 7584194665))) (node (node (lf 5838725143) (lf 94563637682220) (lf 5838725143) (lf 5838725143)) (node (lf 31339772813353) (lf 7379517380278345973806) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728715) (lf 972867688861040652) (lf 1728715) (lf 1728715)) (lf 7986815033)) (node (node (lf 125906229502117) (lf 117658348077086) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523358271) (lf 9372081019704308629600) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 8560226080294565445652) (lf 1876069) (lf 1876069)) (lf 3449251)) (node (node (lf 3154485291) (lf 123158187999296) (lf 3154485291) (lf 3154485291)) (node (lf 14564335817) (lf 1130504672546062372) (lf 14564335817) (lf 14564335817)) (node (lf 16040943819) (lf 140751985213476) (lf 16040943819) (lf 16040943819)) (lf 3539273)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 846771849111306380) (lf 16912449620) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663115) (lf 1130517868027969592) (lf 1663115) (lf 1663115)) (node (lf 139104396091597) (lf 1153049059096592422) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 909820592747806859) (lf 12886237248) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702859493557) (lf 7379508369780556333096) (lf 134702859493557) (lf 134702859493557)) (node (lf 133055269986450) (lf 1153011673687425032) (lf 133055269986450) (lf 133055269986450)) (node (lf 16577896691) (lf 1108019663248212084) (lf 16577896691) (lf 16577896691))) (node (node (lf 153935386165268) (lf 918834384642424867) (lf 153935386165268) (lf 153935386165268)) (node (lf 105565532897460) (lf 9298059832039456702516) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510338079) (lf 6051207674188580175886) (lf 6510338079) (lf 6510338079)) (lf 141304224719085)) (node (node (lf 127005338427527) (lf 100067101294636) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953575609) (lf 1130494775330652172) (lf 12953575609) (lf 12953575609)) (node (lf 15369543845) (lf 1153012774138593302) (lf 15369543845) (lf 15369543845)) (lf 3359007))) (node (node (node (lf 4630683653) (lf 3178857) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971431) (lf 774706002963824670) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323589) (lf 1130537660042870852) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324271) (lf 1044953873154637880) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1215997190170861578) (lf 17046683715) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 65424633258007) (lf 7379481350381815316524) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384919) (lf 972891877848776712) (lf 14564384919) (lf 14564384919)) (lf 1135041812513980596)) (node (node (lf 12819095703) (lf 112155823800387) (lf 12819095703) (lf 12819095703)) (node (lf 2056381) (lf 1144014369366638646) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348688) (lf 8707800029585975410702) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 140204310388927)) (node (node (lf 57727112241161) (lf 117659421818926) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 1130531059349127182) (lf 125907840344261) (lf 125907840344261)) (node (lf 2023655) (lf 1098997066401480726) (lf 2023655) (lf 2023655)) (lf 3195179))) (node (node (node (lf 2617319431) (lf 3211639) (lf 2617319431) (lf 2617319431)) (node (lf 7583834159) (lf 9297978755151535980574) (lf 7583834159) (lf 7583834159)) (node (lf 16040730767) (lf 17181925592) (lf 16040730767) (lf 16040730767)) (node (lf 140203773452463) (lf 1098997069488488516) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161436819) (lf 1144001175226966046) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418967) (lf 9298023798844391161900) (lf 135801968418967) (lf 135801968418967)) (node (lf 778323) (lf 5460875833932270125068) (lf 778323) (lf 778323)) (lf 140204310323415)) (node (node (lf 1351717) (lf 1144046255204073539) (lf 1351717) (lf 1351717)) (node (lf 1581245) (lf 9372081006510169096264) (lf 1581245) (lf 1581245)) (node (lf 106994141370981130044981282) (lf 1153011674492731412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1157564759124345056)) (node (node (lf 128104447402121) (lf 109963377180726) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 1130493676490096662) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 8707691955289546227748) (lf 132506789159081) (lf 132506789159081)) (lf 3408193))) (node (node (node (lf 9740205152082650513412) (lf 3539325) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8929043885775664726162) (lf 9371909846634584522782) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473473078755400) (lf 1152998479547695112) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192107241) (lf 8781713142954398154832) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615985488019) (lf 1135001675037114412) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543159) (lf 9297978763947629002798) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 972878683977482252) (lf 1810525) (lf 1810525)) (lf 1693418338862825528)) (node (node (lf 8412526037914533249156) (lf 139648580960286) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228243487) (lf 1130485978969063432) (lf 4228243487) (lf 4228243487)) (node (lf 7047258149) (lf 1044953870738718740) (lf 7047258149) (lf 7047258149)) (lf 3178761)) (node (node (lf 15772000427) (lf 112163608428616) (lf 15772000427) (lf 15772000427)) (node (lf 15638012041) (lf 1130533259848810532) (lf 15638012041) (lf 15638012041)) (node (lf 68726792478797) (lf 1153052357497307172) (lf 68726792478797) (lf 68726792478797)) (lf 3490125)))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 138552827412566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 1130534360702631992) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 1153052357631524902) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11610988683) (lf 13690830915) (lf 11610988683) (lf 11610988683)) (node (lf 134702859460773) (lf 9371765736944066543656) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262509879316) (lf 8560036922513145774088) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880243) (lf 9076861061328427384936) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220749) (lf 1008906383028650038) (lf 1220749) (lf 1220749)) (node (lf 516157) (lf 9298077846437966217268) (lf 516157) (lf 516157)) (node (lf 15101321431) (lf 972867688995258382) (lf 15101321431) (lf 15101321431)) (lf 9445872513900345131196)) (node (node (lf 8486322021408760414342) (lf 11543412780) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1153027620231151800) (lf 1130531059214909452) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 9076626829067826954262) (lf 7986815079) (lf 7986815079)) (lf 3522847))) (node (node (node (lf 11074084997) (lf 3391851) (lf 11074084997) (lf 11074084997)) (node (lf 131403384938639) (lf 7527055295275178770462) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 138003206504528) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194347) (lf 1108004267937939512) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 783715955963707422) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 9297942734051098345516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 1153035862943596552) (lf 135804116164759) (lf 135804116164759)) (lf 138554908639412)) (node (node (lf 1581215) (lf 131948912214083) (lf 1581215) (lf 1581215)) (node (lf 1466539) (lf 9371954895824997842998) (lf 1466539) (lf 1466539)) (node (lf 123709890961617) (lf 1071975468100337678) (lf 123709890961617) (lf 123709890961617)) (lf 9445881521099197104318)) (node (node (lf 31338833158153) (lf 139649654702126) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026932878649892996) (lf 1130538755930636302) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7584161895) (lf 1153049058022850582) (lf 7584161895) (lf 7584161895)) (lf 3326257))) (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (node (lf 7583834153) (lf 900806792530427934) (lf 7583834153) (lf 7583834153)) (node (lf 1826959) (lf 1130538761970434152) (lf 1826959) (lf 1826959)) (node (lf 1974385) (lf 9076861041537218084932) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645083369476) (lf 92364614426664) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7010591510958326464662) (lf 9371846803936382615596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608356753915930) (lf 7231790286609372577804) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1144050111280365782)) (node (node (lf 88255274414894044026257412) (lf 94568603549726) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091061) (lf 1144026463994544204) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 972878684514353172) (lf 1876131) (lf 1876131)) (lf 1157564758318907584)) (node (node (lf 128105521160329) (lf 123157516910646) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 138003206029334) (lf 57729796874249) (lf 57729796874249)) (node (lf 1049465172316979368) (lf 8560172045895129923620) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3547567))) (node (node (node (lf 900812293645844612) (lf 3441023) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64325255864341) (lf 6420241649148895789096) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206729) (lf 8781289765007005958152) (lf 15101206729) (lf 15101206729)) (node (lf 141303419363537) (lf 1153052360450097232) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 118208171532423) (lf 864786796906020910) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543157) (lf 9298059828740921819182) (lf 4362543157) (lf 4362543157)) (node (lf 6241820749) (lf 1153029266142167052) (lf 6241820749) (lf 6241820749)) (lf 1040507)) (node (node (lf 88858040197222780681601030) (lf 100066832859176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575599) (lf 882780298318929928) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 8707908119275567382548) (lf 7852564549) (lf 7852564549)) (lf 3326217)) (node (node (lf 8633859947400709554314) (lf 131954818023496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 140754334023716) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 9076626837863919976486) (lf 62129722466349) (lf 62129722466349)) (lf 3293521)))) (node (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 3154468879) (lf 139653010145376) (lf 3154468879) (lf 3154468879)) (node (lf 100344827939109294114947140) (lf 140754334187576) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368016167084) (lf 8560172056890246201400) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13758472325) (lf 15033720928) (lf 13758472325) (lf 13758472325)) (node (lf 9002857885867424759956) (lf 9298059825442386935848) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1540295950055694418) (lf 972878683709046792) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 7852679253) (lf 1153052362329145452) (lf 7852679253) (lf 7852679253))) (node (node (lf 120958896734348) (lf 963875879145463872) (lf 120958896734348) (lf 120958896734348)) (node (lf 516147) (lf 9372080995515052818484) (lf 516147) (lf 516147)) (node (lf 17114587351) (lf 9076536752677232869390) (lf 17114587351) (lf 17114587351)) (lf 2089087)) (node (node (lf 31338833174565) (lf 138550008840236) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 140754333827084) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 8781532967083465801750) (lf 7986798631) (lf 7986798631)) (lf 3260709))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260750) (lf 7527082316872943042590) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707800064226900869260) (lf 1130537660848177232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192058031) (lf 1153051259327840312) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745353871) (lf 900806791725080606) (lf 11745353871) (lf 11745353871)) (node (lf 101717107957911) (lf 7527082324569524437036) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509769) (lf 1098997065461956616) (lf 123709622509769) (lf 123709622509769)) (lf 8523800663)) (node (node (lf 15033958558) (lf 139646433132611) (lf 15033958558) (lf 15033958558)) (node (lf 4362575925) (lf 8855355995265201438784) (lf 4362575925) (lf 4362575925)) (node (lf 141302345441489) (lf 1153051256509267982) (lf 141302345441489) (lf 141302345441489)) (lf 141304359002305)) (node (node (lf 7046897705) (lf 112162266251316) (lf 7046897705) (lf 7046897705)) (node (lf 1892553) (lf 1130504671472320532) (lf 1892553) (lf 1892553)) (node (lf 7047028777) (lf 6789149506826970382372) (lf 7047028777) (lf 7047028777)) (lf 3359031))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 7896125284738862252062) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 1130538762238869612) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913489) (lf 1062968273274765392) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1237015) (lf 819749701120606252) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 9371864818334892130348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056413) (lf 1153003977374351372) (lf 2056413) (lf 2056413)) (lf 1144050110474928310)) (node (node (lf 99517145063557) (lf 105563719991326) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564735) (lf 9298239989218691383372) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 8707745989688981749780) (lf 1990891) (lf 1990891)) (lf 3219847)) (node (node (lf 8560118005452542083208) (lf 109964048269376) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027399365) (lf 1130537656955863062) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133265261412394) (lf 1044953871812460580) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3293509))) (node (node (node (lf 1006739467) (lf 10603749406) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 7527046293573482151976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178579145) (lf 1153002877594271752) (lf 132505178579145) (lf 132505178579145)) (node (lf 9445818464107210014928) (lf 1099005866923688040) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 963857191810515078) (lf 1080959579020197934) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543145) (lf 9298077843139431333934) (lf 4362543145) (lf 4362543145)) (node (lf 16980386013) (lf 1044953870201847820) (lf 16980386013) (lf 16980386013)) (lf 2056435)) (node (node (lf 88859811120685952352403462) (lf 11274977320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292319) (lf 138003205914632) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 6125057705276382412822) (lf 16443580645) (lf 16443580645)) (lf 3162383)) (node (node (lf 7315234853) (lf 117661435084876) (lf 7315234853) (lf 7315234853)) (node (lf 128107668906121) (lf 138003206160422) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057873101) (lf 972891879862042662) (lf 132507057873101) (lf 132507057873101)) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p34196 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16947ff4ff38286069c7f9502d8a32151a815c68f0dad40a62488a90a04f052477b5025806a01ca811cfd90159408601a8070a03f00cc0384f8f82f6096c3d2cf8f0f4940760198072a037169c0e783f720054066154817ca01f00fc807501785920c4a80ac40708b53a3e0a18e8ea02717742fd4fd78b4a3f5a808c53b09913f5e1f58fd6a01f10e41db4fff8b023ffa806c4b309d9402e28e84ec8a6b14d42634f498b460fac7a4500983021b6a803c69306790b4e3878750859b0b34169833c832f05240cb50058b4a0f8c801c5810bad3fd62c08ff49d1f167c74750018bc218827ffc3e30ba13ff616381969ff70e6401383aa9ff33fb430e4ff78d1e1c3c3564f9583e60cf23edcf950fb53fd60218ff49e9f169c7a74ff587e60ee27f9c22102f53fc62a184c89bbb150c6ee412f825e0cf27f7c22302f53fb62af86ac9eff0f947bf45398a723fae26483bd09853fa62c58f809fa30ac47e84fe782623ef23bac8170ee93f9602c807685bf16bc02e83cc85bb0b7419882de9fc700cc7d94fe18afe175a7efc05d0b5612ac1e64fdd8d5a099c3134fd182863f427edc03700ba01da7ecc7a90f0721443c14fd7895e0f327eac00d001203f27e9c00901fd3f462cc805502f93f3e0eb82a587fe01e2150c2a506560a8277bc0691ded3f3629186410e613c061c28f009f970d0c19f834115851ade26f84d907021cd2082c03300e200440524101820a004c08046b1828e00f40b446278d6e155435846238c4e154c3114fc98b1e05c27e3c2d50592076a7e2c68f1f87162c3574fc181de032c151830e83330dfc1c181989f7f0df416b4fb99f7239727dec0c501fd3eee6818cee9a7315442a986549a6b34d43748d38906b1f2c41a4ee58b0e3b92681cd030dd233fa0a9c1410052080c0a94fb99cc61ba47124fb7818a03727dac08301813ece04180a48dbf1bf437d87528db71b6c2ad86de9f6316c40cc4faf86ee3c127d6c4fd07751f2643d83270fae1f227d5c2b710ee1f0e42c87c29f5316a439686d89f4f15541dd4fa58b1e0eea7d1c14b03da0072747c2ab02f938de74786e91c6d3e86131833c9f3f1b947174f9d829216b42b24f9b904e1dba7ccc0571ed93e5e7cb89c90d4227027cbc6a30d4a283a3cdc06f0f363e5643087708f6b21443da4f938b8205ec7c8c827105d1fde40b87f69f1f217c3d84f8d8dc631027c5c1eb04713e2660c827317953e1e3508a909f0b124c7c1c8690fff21643ff4f8187ea3dfe01c83b89efb159437f869509d93dee1f985d09ef316842e9486582823bc40ab476590ca1d9440d852c90af21a437687678ece215a7bbc4f50e090ea61cc83a89eeb05040a94f7380b201ca382c6f50e091c1e37a83470e0d3dbe37f8f6e9ee30e642b683d107511df63be879c9edf1a442764f6d83d602240604f6b8a4e0e1c39b4f698dfa147c36987349ecf04541b580e5024d3d9637b86bf0e453d8e1a485f90e153d8641088230fa51c6e37e837b0a361d1439a85a906a213fc38d8f5f8bc201ea7aec51b0dfa1d147adc37b0e6d3d6625188090f251d7e281871a80f71bec38c871b0d1e16142b2407980f6002403c475d80860ed2213c0070ebe1d72043c087084e02927abc52f0e523d5643888188f1721643c54f438a8212bc7a14f53870a1ce27a8c581076517562c181c90ba93d3e0a482c5039a065a7a6c56f02a53d2e1c087329e9312b41e64f47811208b40604f458a0204fa7a1c3e7098d3d06135833c9e7f16941e64f3d84c60b6279ac12d1e6a030279dc04301b93ce67128e5d1e6f1b9c7324f35802e03fa799c0c502051ce637e87389e6315441dd847107713cbe2c3843507753cb60f5820e9e5720bc420c85f10813ca62238449096a13b2793c58f008a0eda3efc8170fbd3c9609680fd002e0302791c8610f353c8625783e707993c7e063833c8f47010414c80dc8ec71d8c3d14f1d89da0cbc08f4f1989fa101c239843c9e13113478c478f9e121e3a78dc629047d1db63c7876d103214ba78cc44b047d3c5e37e81990b5a16c439c4f158b62065a789c14903313c4606580fc9e1f031407e4f0d8ca63c2e05f823e9e1321cc40c4f07817e3c160f5823e9e073bcc2974f018dfa148c32987369dff05242d98198908f1f743bec8510ef91e164238784907b214441e4efd8d1e1ab23dec4fd08791dae3b587bc9df71bec38d4ef990c21f6a77bc5b3032d3bd640c880590e62012779ceb51035202e411880a90131d9c4044ef18fbe205c3d04eef8a06110a776c34d1da91cce37e87329dd71f6c43088309dd3093c4d44ee78d460d1c3844ee58bc2187a771c7bb10b221a2770c1eb04753b7e2d185d09dbb07ac30c815d0421176e2a886d88bb317642a885da909716a436c47698ed2212a76dc87110c53b66170833704853b5e0a5814d06793b560f582149da71bec1ad861b0e393b463b687bf056d3b3e760838c9d9b05641a9820e8f73219c3dc4ecb890e125a764c48709453b1e1318ec583d60d4c19e4ec384aa264a760ceb50f9d3afe1b1836115cd3af62c583b89d771e64413c85f0f491f563b587d48eb71d6c413854e9d730e141bb87509d6f031400e4eb590ce2192759c7cd1d6321cc3c74eaf90f21e56411879490e321cc4384ead86a60842755c87110e61f32299c409087514c629984cb0a61) (ReplayFast.packedGroup 6 0x1741f28dc5203e37043358d1b19c211a484189f2908f15cc03f802b0402025442383a899cb376c0558f93079e0fbc02e83e5203e014c6748599035219ac81b8d89104e01fc417900d19c933a611080531bae33a403f802b083202b43c0877f1df21dec3f883a9012a11a42a482531b11426e02e8070a133105c7b85097a10611a2849c3ed07ca3752840c407087541de1c0833ca0970164038501989fe1c5215fc2bf020533464188ef913e6407c6684fe580aa40627c9c0ab07de02ac7c983ed1bbd3f6634a8fe49a2f0fb468b4f938156376c0cd83cf07da0f946e18d170b3237546c3c56d0cd617044178827206d347e3478fe49a3b1a542474d0f89fa10ea055d093015527ce0158f92815741fc05545778aee0eaa055cd1f015634744f98d0e9a3f347c03c4d858f0202b268fc05d079a164c7f98d1d0156376c0cd8d1f13e727cc07480e7139e25846c0c52506fe04d26bfc22102f5347e6c28d7f1b0e014c115865f02f61ea44138845105e412c3184d1d9b02376c840907f1a323f6416f8fe91a3e1b8c68e4fc1839e01e26c0d0931b013e0601c8f638b020eda6c0c0791bb602ac840805d05be3cfc1e685931b0201442a8819b203a3e0483b807f1f8236261108f629b0336046c28d8b1fd21b8c6c4509583b601e2849c05b1e4942066ed9081212300e4847c05d00e5423613280d0a11719d42e85089839e016c03a50878b4640aa7a6cf4d1b9a06a46df4d819b0a0f446c05085880e10f2841c7f50fb9420602e8f3f1baa0f446ef507f80ba3cfa83ec527026941ee205808e9db30df476c5079866e0b826e3c419075102ae02c8f3f015601e268dcce108323702055cddb00b23dcc01c80330336003407f812102060a9c055837f003e0f3481d8f251fe614942c987391b8e34646688d1b1a2a197c7c98fa79dd640326e3c05903360a9c05589f313f63e9c35f8dc681573f6483b807f079a3c942c98fc100a605f43d48783015541de67483d119c94186806856d005e20c477c83aaa093103c22d503780a608842cc817aa01b15b42e04ff38b560f327eccd1907a234527e0cdc507a237027d3c053044205ec7ec80b09f4b150c2634f9f8afa17427c9c4191ee13dee2c383b69ecb16041dc4f63815a3f640bd4f4d837e06946e24f358b5a0652792c5b307993c5e0628fc09dcf16647c948738ad24032433c00d1f4d21860228fa490b3017c792485180be3cd2426c1491e2d20de0329060905b012c824482b8cba40da411c04f1fe520863718f9e902f05047a648158dea3d8a38dc71b1eb9204e2888f64902316047bd4123822a048a094c11502511c3637a870c82af05040ab4155828205521d6c399075904ae08a812a824f04540934125822a04920bfc14302fd05de0a1817682f7050c0bd4179828605e2392c6f70e491cae37b872a8e4f1bdc39347238dee1c8a3ebc6f51dcd1c2637a87088e171bd438547298dee1ca23cbc7d70f2d1e363eb878c9003208c41047ef904620023e5c8230fdd1ede3e587b68eef1f2c3bb4007902e001a3f6c84d0fd91eee42c87ba8bbf219c2ef476190ce1d82193c867064d1fae43387ea8f5f21cc3d747bf90e61efa3fac8510fe907a643081e88ef721843bd45df906e177a2a7c82d0a9d203e415854e89af205426b47c79026135a3d7c80f09ad1d8640884d6864f1f1c19341e98f5e07a2003c761000d41d62af861e833305240cc4fc9828e3f220a9c57502a53f3637e8fcc8ebf1bec3af4f5b8dfa3d6a790c0671e4117562d385d49e8f01847a3469b8dfe1a6a0fbc14b03ed1cc637e87308e6b1bf439a47378dfa1cda0cac1490329064e0a4819282e3051c0b8416f828e05ba0b5c14702d505b60a3816c8bd71c042f547198df61c6238bc6fb0e2d1c5637d871484df05341374169828e05a238ec6fb0e393c560328f14a07f148c81f503b8b5e40ea7a7c0651e9d3da61c08f689ed71bf47b54eff80d23bfa769c5031da541ce21883b684330cdc19982d88427084c1968218a0e3137422d506f8c8a1a0a836c3ed00f141ae01c83e500ed3e4e0d48f929fbf0fb402e85ab1fbe0f3425384510a7213b2834c1cb00f1419e1f684ad05bd41962f0861ca0c7048409f500f8b0e403a763c37d1d8d418606290608f5b1f2c3d6500d837e403280cc1ad2031418616a8102a0bf00d47b9505d8816110282dc2bd067941662038440a09b015c0394fe58b5241327c9c143044619847c94f919f2217021fac03907ea3f9278ac14905aa3c5282bc2c706253ff60a48ffca0ab206c3fec8670ff9414e066848ea0a3050c115817a87570e641d5417d828605f280cc1430b324062827c3570679413639686d69f6301940a482d51f613fde2c28ff68007000c037504b8a96170277bc1491ded3fbe05b801c9bbb050c7f74ddb9bba376a77bc2c51ded41262cc8ff2a08f15b42ca90458cc217027fec5b11ff9410e104833c9bbb37747f548358eee20d42e05041906a1dda81fc6531ea5403633385c0897312e48064fd780ce3f5a81ec45709d940ee03384bb079920a6318854f108621844144f578a1a3d5a41dc861107540e620384ec90bf02b43bfc85f0efd21164288844a06f08042b9841d202540d63d282589f1f050c7c75033806a01da424c7ad0f962122818c12d01fd40be01c80728f8b21cc3e283269fff)) (q (ReplayFast.packedGroup 6 0xf5472b8c5f020e35ec2a0875d0982108c2168dc09baf111c6e0c4ab094e13b22a5c7791d2e0fd4664854b079e0f5c1ea8e711cae00fc6e0454b8ef23a5c2a58deb0ade3a742ca8fdf1bae37843ba88332089375e1fa8cc900920134027804b1b72384c69e87791d2e3f7c74e812d1f6a11343418661130a27dc1de8dd69bc3430c7ef83f500de33222a5d0c31fbe0fd46648de11a7a012c0378de11a7a3a743bc8e970b2a3f7c3b78775108220cc330854b0b81378601e808321863a743bc8e97089a39c432f80630b2a3f7c1fa8cc90d0626144fb83bd1d123cd4419877500de01340278db91bc2384a868c22b0889430e1fa8cc9004a009c6f58e570b1e430c74e87791d2e39c432f8683219f27dc864c3e11d11430e1ef8dc6a0e7010c75e4dc7807e41ca3bcc3f519921de402690c28ef343443bc844d1ce20fd466490c921c6371a864c3f519920f4c8754dc79d3a1de42268e710cc63f7c1fa8cc900de1dc43b98ef90fea371c858c1171a0d371e8588041008637ac6e38e56a16342c423450ab839242aa858c4130832395c2c090b0a07b114c81e4ddd8b3a37723bcce9d07ea332469e804b044a1de43bf80ad00fe341c08b8d3d21b638f41fa8cc91d3a1de441390df1c263d3c8674779a1b638f487483f51992012c7ef876f0ef201bc8648d0700fe43448648d07079e0fd466490ed1cae0f4c7388e8921df150426450eda1d2160402190e7076e37ac20981fd012943ae8708e56a193431c86450e987ea332400f8025004637ac6bd90e783a6160c872c29102dd438e01380231cae35ec870cff51d11437e2ce8822a1b309d486c50dd8afe174286dc3f51992042c86150b78b3a008485b50d98af205526e3c57b1b8d435e20485eaa1ab098c16d50d3807e3d92868d0c71af542de1158f9b80de3e6c0bd4fdf9fbe42dc74b83f51992069c0de81b31c2638f46f58f4f0082433e7c98db8a19b1694865c3eb0bad431e1fa8cc9020e430e6dc8fd71d1142de1fa81c1199142c61f183b6a11316cc0ca4fdf87ea33247ef81b31bd53f7e1fa8cc9211238f47ef81a71c2542261fa81bd19913f7e0cd83f51992070474b85831e9e05bc6dc82911f27041c6bd43f59d120fd402e83ed2039370621883b487eb37040cd8fdf1c7a072c70983f51b7201540eb8e970b3207446f58d07005207f440b8799104e35fc69e8f9302f5406e1f680769b8301e41f68e8887eb341c744901b07ea395c84483cf07f60ffc7388dc11d2d4226683807920373f7c71e819b03a2075c0e58deb1d2e384c2b781fd218a1e643ce88270f6a40dc69e844d1ce219ac7c982589fbf3a2480d90c71fbe3f5c6dc4fdf81be3f7c683901b05c607540e78deb0426384c16e81fd0552263a7efce8920360ffc0198f731b723f7c72b8ff521613f7e80d8033218e07546f5857b1d120ffc8448e13216e3f7c86087a71e46430c864c1171af542de80d8c5f036206946f590b71c25431e74482a5203542fe2a084c6a16304246bd501b9d2e3a94744901b1ce214fc1fd84c89dd70ea477585c0a053014c85f501b9d120fb40df8e890dd23a847f48e571fbe0f443358d171a0e406c709805b2039406e0df8e890dd23a847f48e571fbe0f443358d171a0e00cc6c3904d1a793f7e7448c5f20363a5c2ca8ea51fbe3a7280dc5931d120ffc80d819b0362175c2c18deaa0373a24858901b1c26167474e8fd708b236e469e8055055208840bb501b9d120ffc2c982e318be016c80d81cf216e395c8198fe11bd635ec1508ea104e640a2858ce8907fe152462f87a70f523c8c3c190b11c26016c80d81cf216e395c8198deb218635ea858ce8907fe167474e805d1fae11646dc8d3d00aa0884056901d2161431601481fd1ee9430e017827302a9430602a82a902f942fe03f8d88a17b016c81250bb8b1a05ba85cc3531da942de0ea803700b642aa85ac58302d942ce79188310b811f863f0876302a942763358661213a39c2858c07f1a0d42be2188e70a11716848454f9384463e4a856c03700e542ae2d385832153065c0ca816f1d8e05b2853c58f02dd429612389aea1470ccc10a50a18b1e05b284fc3ef00f142762258e9ca12700dc0384fa7806215bc2e088311df23c8c1d48f75082607e47f14f9388b23a726c3c5991b0d3cd61e783e107ce395c738865f201911162cc81af02f510fe21f84dd08893cae30986829bc305242d98dd71bc23c4a6f2c2370b5a3c4a6f1c2371e69378600e80ef0181375e0c080bf0201345e7d389f28163123434b80d0815702c468b80aa9b8310644f987dd0fea19ac2344d1b841217940424ce786ea0e5a670c52d0ec2206a2a5c54b1a31334621c83ba90bf098c14d40b181560fb40584633822e0a82058cddb19a202c40e5805b203e02ac2d98ef7032a086c8498ce119ce360c03f89f300a2217c3ec40b199a202ac1e78ddb0b6602c2270c1f30ac9066627084e708b502c68498ce11b9615b43358632800b096c002838b20c502be0cc8d14800b02c400280ae9a3308943184d158a4a04d2689c5e9010b02140fb4633837e1b9c3748de51bc6379c3478d1f0dae378438f8595044a18cc79585c099c30fb41f78dde99a302ac6ed8f9319c2344c1e783ef00ba0f9468c8d150b3206a43358cd1201933a61ca8ce58a5204fa670cf9301560f3c6ed8ce507de) (q (ReplayFast.packedGroup 6 0x16c40c9515389ea1f5a8a8c48b01a1453e1a88efaa29b136c25e514ba0763c9416c5127a24e21a28a4c62d228f0dcc28a87288ed71dac3795145868a054417d8280a287103c04751418b1205b289fc4fb0e151f2637b86c104c21f24393513d8306062c188482d8d2e20b26bec0d51af944ee3768f930e4d04ae3958eaf02553c6e0538f1a82d716240b55139864e1f0415951378c5a1c9289ac181047544ce278852aa26316342c4871c9d131434744512f8bf213ec386512d86ba3bea895c4fb102909f619281fb04f944a635086eca0031614800476b8ed62172893c7ff092d44960c58fbea24718343008564a1f7144487d512186ce1c9a88fc3470d4e1c2288ece570945446e400885aa23313fc1ad851b0e7a0e0477d87350e6e181488150e786b6439a88bc159053544563168728a227098c14f51118b0e0ee2401c76b1005443e0c382d6a21b145474b4e7189f21bb47388708a21713fc38c47cb8f96107a884c17305693b8e1a38ee30e11441e3e18792a1cf13fc87351058b5a064a881c5a900f544064388728a1ff1f5442e50e78e8e439a87eceb50e1143ee35f8726a1f3083c2c4816ea1ef1c3c10850f582b20a72879c6a50dd943b61e38564a1d7018400e50e98be61c12873c6111df5438e400852aa1c33a5c35088751d6a3dda86dc3730e4e3abc09450cf9ede1aca771cee304fd431e43a90b19d6a1f5a857c337042141fe1998210a09f13e435087089f271d9c43b4f798ffe124a7a7c377047d3ade36287269d4b03a415b4e9786da3a2636087269ce31d9c4344e57901621e23e5c7cb10d921ae2c6816a8fdb21a43b386f2884321ac3f684209c7b083c709c1ef0c3937ae02081689bcb037c35c82da9bc7060411c4d7b8af6431269ec3ef20fd341e02f8eb699931acc3568263209d20b6063826e884701846f243f587ea116421147798cd617023b7c51b0e6915de24885768a97163c1f88dc6885701846f143f587ea33242158e131af6152c0d08e3d008237aa2a5c54b07ea332469e804b0ede395c013806f0ee21dec6bd81171a0e01fc04984191ce2112c211454b8ede395c21183f519920f4c2a5476f9af610ac70983f5199234f402580430ef2341c71e8e891fea3a5c7528deb004a1dbc03783cf07ae42bc3ae476f8ede209c4164ea59af6010c744858f0e2138f66bd842b1c260fd466481a1035606bc6f58e3d21ce3a5a3bccea51d2e35ec0218f4f0856384c1fa8cc9035e34f403f80210096108c1da84131ef21dc43bc806e9ef30fd466480210ef6024a7a7c3cf0856384c1fa8cc91a7a3a9474b8599035e3cd43b7882710453a968708d7a9b7300f40b64d7b9af6431c74b842b1c260fd466481af004634f40258423206e1eac3ba806f020e0f5c6dc8e891ce216ac790442b87ea33247528e97219e38f47a78db91f263a9474b90cf1c7a0fd46648ea11bd606cc2154ea18082439a215cea51d2e433c71e81cd21d210ac1fa8cc91a7a012c75087a10eea01bc1e785d89d43108c2158ea51d2e433c71e8f791d4215e486290b0a19f3a9486d8e969ef315fc0e68f78a19307240b746938d2609ba854c58f008a42a284ec065058a065a7efc0410b1a0a640b74ea58846112c87983f5199234f402581c11d4a395c013806f1ce219ac3b987f508da14a47f58e889d4b43cc215909d219d317e01f83b48e230f841dc442b87ea332469e804b1fbe438c3888ea51a0e00fc2158e89086f0f841da442b9d4a341c388842b086e43240348c5f21d63c92752c42321e61c440cd865707ea3324010806f21da1dcc20987f51d4a19dc2348e70a1e7108c1fa8779199143b61fa8cc90042066c03787711e4627cc6f590c91e4d27ce2b790c48e23066c21183f51992395c1ea80270ada01bc3b88ef91e460eac75286771ce21c444f98d068e23108c7528e570ada16d43888deb038a38f43748ea10b1a115431b84511f3a04747b74711884619dc1fa8cc91cae009c0cd815504e21a9475086270e221d1c87690f19fd61002876c0690846317c792845121d7370474450e388463a5c33a8ea49fbf108c3228fdea1bf1ed412c4fdf884616b403481949d3b07dc19e45e98bd207da3bcc3d70a97112c738442d8abe154c35944239d3a3f7c3bc8e970a96341c211842d1bd6430e2b785950cc242cc8624f358042012c037442d9d3a1de474b86611d1210b43ba883308463a743bc8e970b2a3f7c80685c11cae159c0228f349def071477b442d885a36e4211854b1a0e3a743bc8e970b2a3f7c1fa8cc921860124027804b1c2634f42268e710cbe345c72b8e8921a312bc1f08f24a187108c1fa8cc90a96341c0108fdf00dd10b621183f51992152c68380211fbe0134037842d1bd60fd4664804d0846152c6838e9d0ef23a5c2ca8fdf0ee21dd477c8833218639c46f089f30ace395c0228e891e6b3cd41dc50c3a1863a22822c58f2089430e3ba8833085a37ac3bc8e971d3a19842118e9d0ef23a5c2ca8fdf0b8240342b38e5707e2411602283b8a04720cc3ba806e9bc300842ca865f106b20d4037442d8ef23a5c2b783f519920134211854b1a0e00847ef806f0ee23c8c8624423885a108c6dc442d8a96341c3bc8e9707ea33241eb8e711d123a7479085b3089a384c69e804f045601fc81190d088470f3c3bc8e9707ea33241eb8e711d12) (ReplayFast.packedGroup 6 0x72956c3531d8a3b5c1338564a457016c91552ab8a0a047a954c78b022149c63689270a54f060c05c823ca54308ec94d823e88170d5413192a08813102420581f6a54b0e1c09f52a38dfa3d4c27685af0d2a12cc36e52a1870a1bf436886cb09c14a7e01f840089c33b5c270833c811b344c0fb808d08814a7606f817305714a6e0308196a53300ec05252979eda3ed4766529584ca03647fb82a2a5270e14782529184ce0cf2947c5550aa21b72946c2670545495e92b82a2a51720f43ce5289867a3b5c0f78564a4f30d4c93c528782ce084a942d1cf1ecd4a0e01f83baa503005c081527f8d2a159293ec05720f949ee04481f6a4f3084493bc283067949d629383870e7149ce3278564a4e31b2c2b2526f83de435a936c7d5071949ae2389058a4d30d640518214a4cf0d640518ed4a4cb0dfc19e526382b2485414d526183de17aa92fc0ed0a26049a89fc5f3227d49760b081e2a4b707c46f152598c721a0292bc337042d49561438216a4a7045c14d52518c6e18f42b2524f88f21a1a926c0a708ba492e28e845aa4930d4c0b3923983d6084231cc6390c7e15926f0c3d71bc13d5e37b8f56a3a316648e851938686464a8f7c4f1092d09f61a2827ca1c314348704d1787a2345a6c3c3d11b0d42de02990b6a2fb162c8be511586e244528cbc50b1d9143d62bc91ee8e1b0d1c38650c38a26465a1f9c58107e540c61a990f49aff06d486146f980be40c215fc0cb057d177e0298d7e83d31be42ef4145828a07a291ac51524713ade1b68eb6a443146491a520f8a3248828eec4fd241d475e02e91d6a23f16a48ee457789f2447a017c02f0aed1c460218710a193160c86450d180ce434281bc1a9206d38de71b86e30dce38d2919c525246547ee2c491faa3eb162c8fa50a1808a4282897c507225d3e061fb8f809e4b01a47924fc9808a3f22923c6fb06ba1c7430a8603248b13b42448564a4870dcc75888710a2a48e409386b901be12f2920c3850c9e0614770523f89e6118c297523d9e4e403c107523b844a451a91cc3730e4d3efe0c08fbe9d6f144475b52378a360e0439a5235880e11cc22d517d876614148be5233870602fc09a523189da48be2d784b3079948b6286852ca457015c11e522984ca43aa913c1850c7e3b82912c7591e01488e5ca84ec9b0303e46c0522189fa11cc2a34f599eb2049a90fc51301ce049a90ec50f0dee14bc7ab88190c523ac47d780a70251486e2968f559eaa1c9a6f1c37d1bc5486629383870e69485e3208f6aa42b0cdc1958159042143ae11d823f010643aa909c353215e0a72908c343209d483e20384730881483623d8546a407480c22d520b80864442904c61b0ebd481e3b68128a40b11d482c520380c63ed2900c3850c861cca8ffc0d91f4547f60ac81e2a0fb0e1c83e51fb807a08340b851f9885210d427651f7838a3ff215dc58523610ae615d831f057111160278444a3af0fa48eb51f580860eea799c0591e6547ce25686da9ff316147fc51f18a7e1d3a8f7c27902a93e462488279152105ee7c8817a8fc315ec01887e0a3db0b6c77f47e18aee09e43f051eb806215ec7ba51e988b208e28f3c1cd219947960a3803d003933462c3803f19a1478e0278ee6a3c3104c8efc56d075147762f0872d0ce219521dbc3df076d476e1ef91da9e073c0c38551db885e3c9a8ecc03d23b147262be91c8a3b31624106816c87e3162c1f84ebb9d763dd28ebc03300e91e6e2bd80310f363dd28eac5150251474e84183a8a3a315a40d785c0a39f3acc1c6508980d24222886c515221a3abc7b35035844640d46ee51cd806215ec8e68d7a9b13014c6c451cd9de20ea28e5c9f321bf437c3ce51c98cf2174a386c0d50e19471e322823aa38b116411d51c3807244428e0c27514f146fe2d385d2a37b083c31150db8a2a436a1f8c3f107651df63be91b92377264412489e8a373091c127899c8efb262c4d98255134d02563be8094a36f3aec0bd51b58392174a8d9c55f0c4927ce0da89f2a36317847ce43b78b0e0eda8d7c58707e20ede21783b6a35b156431247638ec6153a545c2ab15150fce1f985d6a3570894056519d840246728d4d0970751469e1d487db00dd211e20e8846907f20fc3ef83a8a34b143c8bb51a3836625c28d0c41b1329467e2d38194a33b10744ca47a58446167402782590f4a05ea8cdc4ad05b546661b2838ca16706d48598816a32f039c09250a98b6601a485451958bfe182c2b2519389ea3b3c38551918f861f422f3c7010bce13b28c7c14b029208e28c6c0f101ee00728c5c1f1047d462630485fd0ac9461e35486ab0ac946162868e891eaa14b25a4c50b0a1a2d228c1c55b0aa21aca8c0c1811f7e078419b867504753a261b68e88a2ff101c21d917d8b1641cc1dc917b813e047a8bcc4e709c612f28bbc1290f1f1e3c296517588ea40528b9c379070e1d5a8b8c3d307a2331a8b7ce49195a0f5c72a516d830208f28b5c5510ab21894341470d89f21a9c3868f831d9544be1ae8718884313ec210912ea25b141c89651699fba0a6a8b3c69d092d0906329823d84820ccc11e481589e63c0c40a5165891e1a5416e516383020b728b0cf6f091d457e3a091558c8645528aec2190475456e3938f9321e70be487951598faa135a8abc6bf1d9145561c28736969b1a8c3528b4c8327)))) (q (q (ReplayFast.packedGroup 6 0x4cdc052440b8df60d5c1c182631f2a3b5c35591870816193c93a5419877a120aa0bc3831e164fe40c292b8a82b0d5c9d4871c9b73045c6dc54138022002405254118e7e3c02a07c503080e49ac1dc8eeea81b14541b98126a3ab0dcc8ea54078b7a501c827540b871a3acc98f54098c8a45d2a03c6a10fd91e067918780a80b149c05f9233080e194c81f845b08e240eaa01c1f1013241eaa00c0a5023d4ffe2c1857f05414fe605f93f8a7fb03648a84a6d81d2039453653fb8c52029c11e53f98c8a08f29fbd02704794fd62af85590db9449607a9124a7e7161430f53f190f61ca29eec72d27b94fbe0f89142a7db06040ed53eb8296052411d53e98316449402f823ca7a73fbc9e953e78a3e1ce29f2d10705654f8e14d93b302d94f861aa9291047606142b253df8b12187a7cac7011f294f7611782d8a7b7192c328856481df03d4077801ca7b302fc91993d7a79e019411c53d5866e08fa9e9c23d2316062c00e42af86da145491a82af024d4a4637f9290a7a300ec01e82a0a79f08fc11c85ad032d17a604485e8a79b0e1c29393cb8e7212ec83e51038a0e44b488185e11ed54f2683e8f17077a4eba9e3d27d00e545ee282835522f548c693a85270dfa48c29e2c5cf249d4f0e0689354a783408480f811ea77f1a3c2ed86aca5b30e1c07c92d89d4b1b0c75253bd9cae127a9ddc48b09d94c0e1aa80db26054d669ac8792a773045c14f93b31ede1ab29dbc743027d4ed634e80d31d9543b622d840d21d936e69d98db90535379628a83731d6221c46f253b38536163414f53b1881a18929d7c06702054e4e203847508b618dc9c9510f86fe443a932c26324c91cae179872b04460ae29d6ceb121854eae2039390a7530a742c492b4a74f0d2482744d58742124c26a841ea74b076c0f1805b1e251026204833ca747140c307871ca74343ec43c8795243d4e7e02f80fc844f0da443887bf044e1f129cec52102694ca61319328a73714948ba53998b621b629cbc37b0e860e5a9c7c37b271d022e275808b081a3a729cacc91190e06e464b539388ea116c31e8565232a4e462c5843aa71f1d0c970534f8b424d3a9c6c6c32717121c7acc5131eb14dce3239372a71303d40778fa2a70f015c02d823885130cdc1448210a70b0d4c1098299023d440e90c91031ed54e0e36086eca703083408f5137a0fe0e5a821c369226d0a1637d83530a0e44bc8968295050a410c08f535786a60a0c9ab537f81be48ca9bec35302ca4caa9bdc35302ca4cf29bcc73f072d4dde2d68654a6eb148c39b87350c8e49c29b9c64d230d4dc61a986ab0c2e1c5a9b7c51506e6098c16c935d25f31ae406f92f8a6db025c047536b837a07040d38df4a5534aa43c95369a2464d9e9588564a5ef0dcc28a92f7228d4d9613386d8a6c7331c0da8c8ea6c3194c81f85b125413abe1b98eaea6bf32640d48cc6a6bb098c16b527d80b249f29adc10717994d663c5810ea6af081c19e5355a57e34529a9cb75037e2e029a5c35326954d462e28564a69f168c39c534d9eda3ed410a534b82ce15fc14e53498b461b629a3c00b01814d1628983731d6e03b497b534386e243ea9a0c35302ca036c14d533f9c7236cc0858cc2a67b00cc107533b9e8e0cf299cc05f1ed93abe0f582391dc2029c3148eaf23a91cce0b39212832744140c98732a66f00340815335831a08ea999c6ff0ac94cc601a82a09d5f3abc8a3510f81ea443a997c1eb1e154cb61c18ec4a49318349244f0b87063c2a995c09d041d4ca607c82daa64f039415b53258d72037c17053238a3a0e043698726a6430e04970531f8a2a3d9a98ec0a30a0a416298dc36105da0e3298cc527070e108a98bc33705454c561a18708a6271b4c39c47278c821ce2269c4d30e4d4c460f583570c221c7414982109e17191478552fb8c524bea89bc6c1226d1c963089214844f089c392530f8d7218a4395530d82b2084a985c407088649ac82253098b120a8a983c1f325614c1681f92a10b6208ea981c15f05354c061c2864f047616c493a484d8d7240fa211c84d084649d297fc70f05414bf61998216887f401421f52e18c824b823afc60f0ebd4bee0539174a36f01548db487ba4da21ea914c331066e48a297cd23525ef3abc0934de5a46a379409352f18a4a191497852f5a08a4bce26d84e708854bc605f9174a5df0534957520183d60e143219201254216c477052ed8c863daa78dd1471e364752975c41d1c354ace32992b2a5d30cc414d52e78e0207bc19e52e58c52029c971c51d22e94aae05192aaa5c3148c39b52bf81764afa96fc1590bda1a749095231a2ea101c05d9230864b097c3e24227864a089c15a52dd9d6a1c2a7f7c0bd1fdd4b6e1328ec4816702e405952d98da60b6a738c6a11ce14b5e1aa826501b20a7c05886aca2f7036c8bd52d588fe3caa969c6ad05394b461a9820524a54b3e1a9860d02ce085a966c06503294b2e356829ea593036406d801ca58f0cdc11d52c586ca0c048e7921ea0c3124483052c38bc20842143c353066e0a1c10752c1891e13b295fc0b5003921367d8884d00c241f2211c423109a019409a52bd81d2043a95dc3810a461cd295cc337065a1382598c337065a0a72059c0b30039292e59880e714954ade133869aa56b0a7414f804102d94ace1c28f06a56310342f552af84ca) (ReplayFast.packedGroup 6 0x3ecc15f94cb077a4f1c9408e43016a0d5437e83871dae190493a873b03b205848c694d1a5ae4afaa65c3551dae4fd493d833d04ca4afa15fc523070e108c37e864124ea1d0c18982bf0d9e1b2414183bd278e4f0c0ee53fda57e09949fe53c386aa1bf41c38ed7257e0364a65428386aa3b5c1418291023e04b426d93c2857f02ec1aa8ed727ea49ec19e8265057e4d528c9c27b0c8249d435c873b01b6464c9408363299e0e343e887671c86057c150869d0dd9533e1a08343133d4a064da94c91359464e1aa86fd070e3b5c06d87430626057c320927525021b3c36494cb0e761ae413d844d0d0617b48c989b5299b091c4cf51938686464c738836113a5532e39d86410b9619e42b286ad081a4c5c2f554c9868639c2a63c5cf1ea14a061c3864124ea0d549fa927b252216bc36e427b86aa1bf41c38ed70c8249d439d928104c61b2c19e827b246607c4164949301dd09ee1aa86fd070e4a04131833d0c8249d43658ed70e76148c13d82e32926531ca62d4c520f9531e096927b257e154c96b43e386aa1bf41c38263067a190493a86d10d963b5c291850508ea45d4918927b232a14cc1f18682a98b03bc207845b08f240eaa49c35501b64b2e9d992ca84f7190493a86b904f551f617989cca7cb48cc993c64124ea003400484bb02054a0632092750d721d0c4e682f304f71cec3a1827aa0e31d0c18990710023004494050718c8249d49fa8523070e108c1aa86fd014a3ccc0fb9291067a1b74141934f03b93cce3208523278e3ccc23c9071023d10862fc83490841390e123824b12e129b6122899084f727ac4f18991069239c20f2c1e504f63c0453642e786de487a13dc9c5143e0794721827b1306275c173826127ca0ddc09b932712d205cc75753e593ae09844c182e7136205d4993c36d026e4f944b45001a25e4004896427b83ca260c4cd8151068a04dc4b48e4313ae09840f2898305ce4c7c3c887b904f603545054e439c860dd450d834f03ca260c09b839712d229b42de81eb1d5e4e8415e8a13067a31641de85d89c87286c0f2932690d721ac72153e581ca4f92993c98304a6266a536ca1b136209344c147c1a64e0984a4987c08e0f039c9ac921e83cb53142918f5b0c9a191c78089b1026e25a408a8a6d13ae0da44e28261113e0dec39a86b90dfa0d3ca5e8a1d0dea0d1c35193270f823ad4a4983270e0e266c0f285ed28f929b61bd8a6ca7cb4f9498f54c5a982287c4e289d706da04dca4a8968a98715dc50554c1869e513aa5fc19505b9513607392a894db0d3ca264a4b94da292aa5ec50700f50b367a382cca97752042b254b9823a10ec7d9534780ae4d1c03954b78b1a1ad2a5ac58902e14cae0ad932aa2070e1c37e835d1dae440aa59c51f0e6d52c600b8013018149fe93f84ec82d721ac0b58714a20f0dac88354af8b0a1ad2a56cf930de150fe076943ea5570d6495554ab80ca3c42a54c1a3196150c61be9430a94f460c38c54a590d605ac38b548fa04200d4a47427f867e09faa51c041041d52861c5813e89a703e4919422790e21bdc2698226a93f0d0c385549d891213b2a4dc52126aa045c24580d1067213b27bec5af1ef9526606a8ecaa92f1f0c9935495a63e1e4c3e186c1264d524e0f38345064d52463099268a64f09841749326a91f004c06e53a186e64e82a46d4192495522e04e811ea5f30df40c083730a2a3efc97c82d885671e443c983270f860874159520986b648228c8c26106c250ac8c882b48143056c050548986b60cf2a43c0cd09d952162c586b2a6a3172c9a854838b121872a40c019002a0302a3fc6c30dd951f676b833d04221a5c0ae856481430284107547b8d32122c137547985ca50aaa3bc35b0c365074769540b86e6502aa3ac26b05b151ce0c0837d1d5d51c626c9070a8df06041be8ee0a7e30d9c9f8546d87d201caa35c48d0d3551a637f826d06793c6e75888711e353b8e35384f901aa3b8a391c6290e45519e19f945a8d031a242278680a8cb0d1c89f5463828e05240ed5461889e3452a29c47928a5517e0ad80a10425517613482daa8b70d9ca2cc2f90719515e3e6887121f5436e36090da966f0d841b38b36a8ab039c08751099d6221c48ea9147014e4422a29c5cf0d1144263148242a1b70db41758261022a145491a90db0f9221dc05381e50f86442411c54518d1e1b6294ec7bf24664a749fc531387024c4aa27c375289b0c241cb544b8b4a1592a24c5030c1e4812a23c73b242d51160c08ed8a887194c11d54418302378c11e93dd866e4f728aec37d03020c24a20879510f248d48a386b90c524572a20c30906e614548ea8127014e037c2f4c5e91bc54b1e09280df22c63efc39692c68bd30cdc7df4231846217a2a1fc36d0d8a3eac75b54358b1250d2a1ec2cb047150ee1089439807a50de2c1816ea527194c9495435806e05baa19c7431e0150c675888711bca0cdc78d542f8b06084aa16d2331e2a4fe2a15c361071950961bb94249e370dcc78d542583d6509292fc36b24bd50a62a886aea84f218c3eb5425a6c2194c77053d987064f62853c045214d441e0768513056e441c09354238afe1abaa10c377072d507e006801300e1507610a8211217700f485d541b836a06cc6505337807a00ec14d527d8e764bb2786c3831e1949ce93e81de8c931924939464fa826)) (q (ReplayFast.packedGroup 6 0x69c0e08e08a1c325fc4c4897721c2261aa72c6791eca10ea85ac52924c11be628380631e7e40f434193fd0192003485a445784f614a423c86f90b9e115c0ac868303c618441858752968b13d42788b44a9c73bcc38454b9892650b63f787d28e2726844db824713d9115e37c85cf08f21a0c29483bf08ae0d2c18594d503c21c4c2ff9195285a4a44116927aa85b0dd41bb8efe8e270c2c0f1886121e1115e294827b08f21be42e7868308a6115c1de87130ea64a9c878471382be078c0ee830b285a1d4c02183570e261c3c94182a2a4af011492b428986a60a229f2c00f275b0d5c9b5d1870e394b564c4918512ed486e286921a9fbb05b47ee52c1a6d64b040d481bf19214b069b58c97034a3282958c50308754a0e1329282a36715548d952a78c12183c1dd52838672099c96050b58a0e18443078fb3023d1be62948feb0df13cbe1aa92ef053e0a740a392c88df31be41aa83bf08f214a485a868308023cbc2c383bb0c1e4b542ff8439023e03649308137072a0e4c9f292811fde3fda930c13f017e29b285ac6f9077a0efc031845708a611e413d85290cf2172480290b524c1370e6e18c95033a322a6e1c1b3034e370a85ac7490cf20d5409b839507264a0485a8f6d254d42d61aa9281216a3f7406c92c91fde02247fb92b09fbb4f8c7ee82a0a4c30d543a98b330a0e1c7400d80d9023e461c93094b88df314a47f586f8a2d33c2c53646f9a2f6036c1aa84790df21a0c20088612506161c08f8507275a0e548b482a0a75b036c1aa917b08f21be434184012506047c283827b0a521d4a8b0c95712ca25744b7896312da17e487046f98a5209ec2298457077a0d5400686790df22cce3a994e10a0e458438e46f9877a003437c85c90cf245ec06d8355077e029c13d8749026e0e541c9855329ae4c1c9e882671e2e0b6ca71850f234a14b41b9836b10324eb459954e392ce25744b7851106da1b1490d54e18ea61b7c28384eca9bf0dbc83b54d5828e53523b6c50f0eda0492958d2b127c953764438247110546b62a891ac8f1f143c3c78124a9b7269492f89aea9b3255c128895ea9af002c00480c0a5130d4c944443f887e1a0a975d2eb1c5153560a481d8a9a70dbc57951f78b9e47dc2008eff10c20c1c0f154d18b0e0eca941c58725054e561988329054549de1c086cb28e941de287878f024d0a361469276836f1bf41319076835b142c29641ab825a03420d1c1ab035a06dc0d181bb272906b60d581c3035a4e520dbcc89035e36fa0d5c1ab29a2067c0db9394a9a337d40d08ca0835737346e281ab1919532e22f897c9bbf377ca6581a303763252a65cc8b035e370a6efcddf1972068470454c58b161ab292bc353007e010c92b54938b2a170288dd11b12bd50b60e584c308014ff61e6855b091d4f962b293eb29754f462b286ad028e0a829e4c4b320794f1e02f806126b94f0e4d582471329390e27a84f314c529b67218a6ca76f13d42798b40a66f0d54957ced7255e0cf25aad17506aa116c26e840f023e4c9c0524a7b9dfe0782536c9a714da2d5453d4e0b844a08847055327a66e4f447ee85850afe1a0a96bc55b0aa21ab2940c147029a4a02969c61308ea4c72953d29126d14a564ac895f04962552940c5630aae4b4a767d21106863b3a8fbc5cf03ba218420051939d6a44aa88dc957048e2562838c50f06ca481a7fbc3550abe49ec9484f33a25625b26f9cdf3044638ca5aac24512f1154e27a84f309e22d52211c11f003a136c068427b8a5209ec9db43e38a1e0d948bb428385fe34a47198c9f1be6012c0d3903484f709ec14183e308461cec2a9864124ea0d5483e84bb1e6603649d742ffa8fa0bfc17689769e673c5c13293ae9e2f0a7c34792ca8aa709ec14183e308460e1c320927506aa1bf476b873b025a4ff494794d08847148c1c392b30846190493a83550e860c4c0ac855320fa3c5c0ee93c708f24f247fb86829e2f173c81d455382b20d5437e83871dae190493a87430a46154c0ee934f0cf24f0c90a8695257e03643478f1701a1154e1aa86fd070e3b5c3209275278e075c23c8683252a4afa1f1c28304f60d5437e83871dae190493a873b04c61b2c838833d01760f8c8ff92ca87c709ec320927525661ae439d874305c60c1c1f1932313d627944f184f50a1644a488d852c87c74a04125897f2992261a15fc8010a610a0e13d864124ea0d5406d8165013a083c19b82a31fee084a13dc3550dfa0e1c76b864124ea1d0c13d80bf24660a0c25d9071251e0afc32080bf246649d41c386fd27f250b411f8837282e0cdc347829e857f48cc80b941727f24a9c133868f23ee20dc15142838c8209ec91992750e764f9413186cb0592524a13dc27b06aa1bf41c38ed70c8249d439d82bf04c60cf479990710aa60f8c14150718c8249d429194c48aa702d493d8553257e03bc96b428386aa1bf41c38263067a1b2c76b82c920fa49ec7d9855305064d5435680d905453cce131864124ea1b2c35c949305c60c1c8c94e439c86262c1288972857f190493a83870a461bf415f917b0a0a45d4a6583bd24610afe13d83010a460e1c211827b0c8249d435c83550e760afc83e932709764fd4008864f20e207dc79992910dba4d3c0f09192a64f4c9c83e51939c864a0215fc523070e108c13d864124ea1ae437e873b2326) (q (ReplayFast.packedGroup 6 0x10fc08f8553053246766e192d4a2d30cdc13393669dfb0d5413192b51b723bf408f8fbd05b538060dd81a11c0133a60438ce48507021c67440f583ea17aa043c5291fd60a0c33a92130116191431e808723fa03d4960916906a619c48c081370c6e18f433b86750ce209ec29487532746461c8ce52138506021c1a98671230218dc31e827b0a520e543a98507275945a614186750a5209ec04386710c7a18dc33b840122d204dc1a991810ea64eb48c38503242545a61a99181072a4daa878d25707693bde2b281ef26d129ee1a9829127010a0e2948ef7099204dc043852904f61d4c2838611220a4e14144808b0a4a1b7c8b490f123fa0d4c77b81f90cae4b44785926514f60a0a8b4c61106a619f42d2845b2302137420693ac96533a2459450f1810e14a413d87531dee022c878867d22d1463ea738cb9035232528b4c61106a64604283910526220a4c9c28a7b0422025c04e81dd06660c4c0778d14a1e3021c292852904f61d4c045845b081a184426e91050c220d4c34191810b4a461a77bc52904f6022c043852508f20efc22d84dd081a04dc1a987530c2246049d640af8aa20f32043c1370a5209ec045808721e219c4292867b08b6139c3a9870f1dee05242d98069015e462481d92b69def3bdc04386710cf207848b44ef7811614941ca80870ce214a413d90f10cf6116c207840d09d6137433c87530e1e0d5c2929175251a3c2c11e92330706463c19b8ef700d24b24151528d94f607dc932831303ba0a440af9400a1e319c4292867b08b610348ba8679077e43c42c386250e1e0d5c9538861001e010c9469188a20b0d5c38e50e3a1c621e27aacf550a5d440688088189c6309444d04b3386620ca414e40f5a20a06541bf80f51a29021e09b93ab29f238c4045827b0a52021a53dceff1b023c92043c75306ae1b7c33e81e302be497423a85250a0e1c743548299282e047c53d94fd010e360459953ab826e38c433b94f922d314a413d875306ae022c2838a6d1e1608f49198383231e0cdc0f88065259236e408f4e31a9f2022c13d85291c6253548b486750c8a18f431b81e124ba04dc3a99187275a136c0348f9d015e3ec495b5169a9f238c4a6a8525011609ec294845b0d06137420685a5275a04dc3a94e31826e53d4292808b08b61a0c26e840d026e45a2423cd291c3a33bc4238e30a2d3169413d85290ea60d5c38e9187029645a29d1c3570c6e18f4203850327464ac49d593e5077153e61aa852904f604dc3a985070e3a0a4c35486ab0dbe53e433a863d0c6e461c7ce814b03ba499418954f9811614948ba835504f614a409b87530a0e1c7414a8293023e504ca7c868308f253f4292844729c22ccc1e394faa9fb005c00680a4a9f70f346c084b5062602bc0ee54f9a2ea19f422d840d081e16949f280a4a42721849095181828e46029b5d36b0ea553de283871ca9eb1914536408b88b2022a9b5c50726d553ce1b38f56a9d713d42798aa4a6a70f5c6bf45ffa6a617fca5d535393f646144e7529787aa391237cc9a1230a263a22bd353037a0704609408b81164b4c22694eb0df20e541c9874901160d4c0318f6d2522115c9be80b724921ab479744578a521be41c9808b06a653ac22b8749072a018c7b6929109924d3494b8fb5259e19e435694f1a2c246768ce8fb8a9d704dc37c54e5807e0ee237cc5290df204fa8c0c14b04211be605d80b50a52115c045827b0ea6184436f8353026604b42838ed70e3a46049648289013a4afc068848b089a1be2a6cc4f309e22cea57dc4f309e22beaa65d4d912a9531e2c48624a977281c22f89fa88470d5496492ef08454f862d99194887f11d421f536f89e613c44fe5327a6de2552957c373234949860ff81fd19f54676a65897aa3030d5c09f8507016a4b2408f4f339e66255a045c44d011545de79383b30eba162c1505161a2c206f40df8cb8a2c3327c0e08e2ea16b098c9ae82db03923bf414e45ff88be17168c289d0811742d48bb94d50a52115c13d808b22f6101c28294e50d060784307860b0bfe44440308753210a0e4c09b8fb51e8e4f82045d0b522ee53541aa852901161d24283813f017e02d405d92c9023e3ecc0af930303c6076413185c51e25022e8bb83550a5242d413d8753072604dc0458679235a07840f180611e8e057c0b086250e020cf49578263016e3c4a045c52904f61d4c09b8393216a0d54993917708ae13240538683298e022c8b08e4519f2467472f408b8d06172c2e28263278e022c8c081811fef40ec16c408b86aa3fdca5d808b018202242f55177a16a115c8bb8fdd86aa45ec203850529ca1a0c307860b22223f7408b9084a2ef14a485a8457099209ec8bb874924c145de1aa80a70a521d4c09b932722ee19e48d68fed2752098c13391610db23ce27f6c5851fda18928bbc68329de098c8bb5327a64e3eca8bbd1611c4a397c6578cf9037a08044b851618aa64584a75850f22ee117c1b589d0a9df53b42eb92b50ab61ab2a76c57f0b060a72a75c9cf13e227bc4fd84f7230942d622690b4a9374f0c4f050b5a16a0c2c294827b0ea60d5c283813f01761b7c0998ed7016a4b2408f80bf1fee04b418382e308ae114c37c83c7293646248bd86830e3a16d434e87130a1a1bcc429885b10e22004744852d09e6274285ac395216953a62868814a9cf) (ReplayFast.packedGroup 6 0x2ef42cc8ba117ae43046084ba1a06e166460e8bd11742419c5f082ab02f2088c22c8bdc983b16648608fd120ce30725dec1c7006e2ffc02e91c4974f066c0e381d126d620c477c8ba70b2616645de51c587da01ca5dec1c7006e1c0437f814727de15945fd858d02c2301c0178fb717792e9e0cd81c727ca209c37f86fd174e16bc83384bb0dc20a9c5ff903702f2086c4288bac976f12c436b4ba7838e07449f28827238a4e0481b8bb70dce2e9a8e2c339066a071c0e882d90676471442c54018dce30429f2c82f03a2071c0cd936b27c94fbe38086ff028e163c2b253e583aa4f9462b906718894f960ea81c703a2304c38086ff066a0ce40a386b905b22b9c2b2858d0dca31529f0c22108b22eba573cc0105560cec19a85ab0476314c1118ae727a30fb4622536b8e0213ac27284df028e4eac2c78f7d26d54eae380833b066a1bf49d58bf9181a1664823900d182e195c33585ab0caa3c2460753ab8e0213ac37f84e509be051c9d58f7d0aca16ac9e886e718614f4682393b98dce31929d8cc5b208e30aa9d5c5890b1a4e8c2cc86e9180d4e8e43993858dd231729c0cbf90dce30229b5d36b182230747f486e318314dae374936b0dce31329b5cfe90dce31a28e9c56d0ad630ba237c4170ae6474c237517f86a245fa03ac05b039601d29b4c1d100f14d9e0ff8f7482f7014c0d4822102f514de29b8dc099d3118c2f98ce8a6af4d5c51085f914054d5e2fb85f514094c9e2d085ad03b94c4632d85dd040617ea983c99d130a09444f4417b8b3205ea96ec337287945d61b384f522e94b563168f56a5a30d242fa8ce8a56b03947b382e926b14a9e0138573075521962bd8864a1770a4c85d528d998604346ba52478042491a92bc04f248f069c037483f883a00ac41f882a82af00c40ab524580b640ca43dc87b224148a64fb845f14052cce1a58b33072d3d562868f5490cb21941d6521d88ca27ba909cddb1cf209d47165137869a44da8fbc333072d46ae1a88716a33b03941b59076a2ff1d2c38c51778a02047a8bac343245a486c40d88251d6a1f548b4d3150dca0e328adc857262944ce35084fb0dea121c28591331032206c3fe8eb509261c24382831b082a1eba8a5c26727b648a2893c85b071944061a887490ebd216e15f87d29017202c42d50f58c06435a875c37321f5438619f9458a16b1cfc7b44fdd8aee1a9c8934f9d86e2486a53dd35709be29ea79ac4f109ea2aa2783c3831e0d361e0d48d869e0700b487a4efd816e4fba705c26d28d535ce32593069a6f00946ed4d3586e64872692c507248d344e9f590ea9a0714148bf47c986da1f22674c4f51e0533061b3915a997b0d5496492ef05451cce2bf873299531434880852c96ab12bc08e4a6f82924f82423cca907a232e23f8ce0b1a4a088c69b47b786921c223bfc34325b91dee4388e8888ab1434287850b14dd11262948fea887f1434287896e85070d9490f41f580ca3ef2046d12b1321022ea6d8958800314a47f58000810f53542eb407d89ca13ac22d400184f6022c0438001011a11d433e828319d21d241c986771f5e47f403e408d811a0004043827b19d21d240fa86710c8a0e548fe8393263a01f684492c129d601f20fac00119d20e540468f2b0e9247f40458faf21124b04a758393010e09ec03e408d80020d4c043808b0a5219d433c94712302169409f8395072607d421f8117011910fe986821302ce175a046c35327fe047c77b808d25a24a420fac529010e0004045867528e2169409f8393072a0d4c33c91810782172477b808d252207b49a092d1270a3cba08ec067079901f6960807c812716cc2b2408d829a45a2000c0010c6e18f432286770cea19c41418087011609ec294813f07261d24046809306aa101c282917f0876481482286328127154c8b0835508aa11440498d13022e047494893d104c6497496a4093a2ee154c8b083550126078492e8f9d1e4a1bfc133848909da046421f4093a11201f2046c283010e14a41aa813f0e924a041c980010c6e18f432286770cea19c413d83c1080245840498505011a0ebc94892508127154c8fb819500f90006141800108f211d433e867b010e022c13d8529027e0e4c3a4809303c249741aa928122ee112422385b300d23c948b4811d087e0464964914303ea0cec922443f9e2e10fc64f8cb90dce330221fc43f021a35bc3738d72887f38bc70e83d5108d04761aa811d2771024e22e85311032154c8b092d504c626246f2895480fb4b549938988800b492c1e6400199d21d241a5843f01160a0c043827b0cae0e4c3418001000a078492e8f250a3a492c8ba93b0800b1a0c1418fdd1fda53c2000c5ed0a5245849409471079e0ef41e084010b0e334408f80db25920eec03e841316aa078c14c800108d23ee2000d1610fe61fc43fc877b0efe1ddc0028d351a06024c79a8001235632f2002c7f90f6e1fc43bf8d291c6608940024b559dfa438237cc30112f110fe04585a50cf251c4141808704f614a409f83550e920e4c940843f233a172c8b49303216a1be408b829f16aa45fc28e94131e7d1be682c85530bfe1be472f820119f142d694090b500ce452c079801d081e492a8cec3550b4a0a0c13d94ef1fba175c13185530b06409c8ce443f86aa4a042d29471077a0f042e485cf1dfa409c8b492b51b72))))) (q (q (q (ReplayFast.packedGroup 6 0x112c5c285dd0456050c34f8b888287050c34582b10a9e1eb40bf484b865e137c4258a81808200f408f484b8f562dfc3d5884b08f61322425c6fb0dfa15043a78b8a8f57008c03b41d1804651640e88b81079e3f6a0e8c3d3079e008c61c8c4503a21eac425487384462a02425cbd90d3e315c8138c0105620cec19a844b089a314c1218baf045601b454047ab8d3e008c19d833506720b840e9cf092111074625790be82c3409c8cd8f2480470cec19a833903a2008c0e481c502c20f3c2d98f2527de1eac4258b8107a630e40e98c4490970f3c79285b306760cd419c83d507a22dfc0e98b7a8f570f3c79285b306760cd419c8b7918520f5c6108c2703a73c245aa84ad23d905860a38023012605840b1858d0b6621cc0e9884b038a07240cd8bc1178a1eac01181c9038a212c0e98147012616342d9816302c22f048e28c128f572f4c5e8804d0f56411c2258c1697a71ba40858bde978b303c0858bd497832f0461c8c0f0dd230fa5e0cf2118223edca0b487390e6074c4258023038a308460685b302162f4c7908c2690e7008c0a38bda83a7008c0a381d30b1a024a0e9c84b004607140e4819b028e074c5e285b301264fbc2b3816302c221cc5e086650b8220c477c8c1d181a042c5e94bc198522f640138417009a469a439c19b1f6e21cc6098c0d18322efc332906090e719a45e087f7106621cca354bc188d2105c0868bc0983b009c84c4bc58046051c5e28bdb8b1e024a5e2cbc503a6212c01181c5183a16240b18161182a30ac62e93a310623be4017810b178e3edc5ed4c1d8046051c049c7010dfe024a5e2c02303921c0437f814718a216cc5e241d39096008c0e281c90e021bfc0a3859327de074c60e8bc518a1307601181c9038a212c2c993ef028e074c38086ff0a922f162c485648a934e1460a41d38cd215246068c290b2e30c40858bd30976074a2a4c549004e105c8d4484b804607140e481d10e021bfc0a38b8116ea16cc4258564976b1c0437d93df0c3a08342098b690056477a425c58d0dd22e1a3d5c0272045074e37f86fd0b620b543704023983a074c011877997fe1ad4603869f0dc6302234fc6ff0dfa101210ec6fd23e5008e0e8802303a608742b5cb8716fe1bfc37e86e3171210162d784ad0dad087635a8c1c8047008c413882f0f561dd40e98599183a066c37f86fb043a101434f858f0526163c0a387790ad6312a34fc4050d6a474c34f4405880a309c1ea90470a97112c624440587be411210ec023104e20bc3d5877503a6166460e819b065e137c0a386b51096163c10e8779080a152c148811e843b013c2b4856b043a31741eb924707c2403c5ce4779976a0f5c3bc4bb58e0213ac27284df187e3df47c6484b983a1ad40118827105e1eac3ba81d30336474c0f4869f8d3e0f5c1ea8c208d3f16642e0869f0cd6308234fc04f004e01ba0f4c3e721dd008e02781d3183a066c01183d707aa07a435a869f02c2013c4258b4ba06e3774227484b809e051c6ee844b0e0213ac27284df18c63df43c1c6e318c91a7e81b8ddd089e10142258c2c880b10147e4444f987a11645d54405808a0cec19791ae843b15a42b58c5d23b630fa0f4cddd26d5008e60e86b50336013c0e98ddd206e008c63184591769008e60e81d30046013c0f488330eea066c6ee859902fa0a9c371844f004e495a0f4d1d30336013c6ee90370b3205f41538bc50b8219ac20286e3089e009c1cc8445049e08740cd804f1bba16640be814324ae1dc43ba8ef923be07a47fd444f8dfe1bf4618884b185910166318c3f089e2ed20f4c6fb0dfa1a94350869f101e10140f4887520862d2c1858b1e8d6b1bfc37d8d8885270a4c35a4023809e074c2cc8c1d033637743c19349187a19ac79882930522318c5e4856b00463d0e2e0904124ad3cc60278ddd0b1e1c0427584e509be051c7988f7d18c93cc60278ddd0dfe1bec37194b718c5362614994b6978b199c8e84783a7de011479841d5872a1b7a0e9c1d5183a074c0e88b811802013c0cd800318721e0c5e2845918a52f1637d86fd0b3a088c6ee86631f1e1ea41c587f508da14a43a98c588f0730740e9819b03a22e0460081d5000630e4380833b0dfe0cd426f86fb028e08e45d7807d044216ac9f78565185216242c6816118a2420462a841715fe1a8c5724003809e112c2268c53175e16746ee87ab1b121dd400141d5983a074c0e88b811802013c0cd81d518520f4c61c8c450896314c1118ddd0f521e0c2268baf015a01fc5cb8bc51e862f625e2c107022e2f128d7c54b235e0852a6dc65d206951ae0868bc4a8b3051c2c1944b8e021bfca25543d8e0213ac27284df1efa30c2a0bc10d17854f9637f86fb0d594f862d281e0a703042c5ed4ae78b564fbc573536b984e31249a4c5ab27dd4cce2258b8498d31c0437f86fd028e15942c691c518d21b84256933298d31ba463453338dfe139437e84e90db212f28e2c10b17b130760e881e10b4a051c0e881e10b061c049994be18df61bf42a1874e977b1bfc37e9348974f309c1e88c369743307c3738c6c95cf112c61041d5879e41120e8c05d03a20f3c85641d183a2071c0ea819b066a0ce49f288271742304c6008ba717b22ef483383ed18ae0b645738b54977b07545d08c44974f01541548ddd02ee4f846294ba1a7ca209c0e8819b174e) (ReplayFast.packedGroup 6 0x13fc8bf41c383fe06c47ba4169800642a20a1c6e918950126a008c4c805f06a40df8bf88057150c0ea4023809e069ca6d400380064fbc1df90450007051c02480930ace00bca2c802b0006050c0118c29004e105c1d48669212d008e02480232112086c017802b000611743d681430df61bf42028c1d0fba1ed420b80270cca070412d8aa7154a45d42374049805e5164015800302860124332856902d22fec0bd804f17523b9c22c8c2c82d3000c0178143005651640248665183a3be441891d103821de49d54049985230040138573082e05a41d4402fa8b200ac0018143009230ac62880270ada00bc601816d835e16643358f42805f01240a386ff0e0205b462d85ab0aca163462e802b1856009ca2c8c510006050c01190890856086c0178bb10cd6012c03787730f6a096c371838b07ea415c2a4416d80925164628800308ba008c314865f005e1a0c4c2404980925164015800308ba1eb40a180230dfe051c8ec85891b123e3489180930b5605b420c8b9717362e3c2b691e282db051c2c4945903a230a2024c00308ba1eb4011833b066a051c0248c2b02da16243148093005e08ec5fd822315090126a2c802b000611743d681430dfe051c013804918a216246c48f8d2246024c2c985ab1802314c11186e6809300ac013806b28b2000c22e804908021eb40a180230dfa15b47b887d91df2209c418802f154e070c6c481d30cae524a0e1c02f0056070c6018599009e05f415386c1043a0fd20e1c1470126163462e86e30d3e0fd2024c00308ba1eb40a18023153600bea2c802b000611743d686ff028e07040d38c51180236247c685b3224500aea2c800308ba1eb40118147005600bc0248b8316f247642c48d8903a62da404986570b2a070c5b941d3800611743d680230e021bfc0a391d90b12362404985650cae164c2d58b9b180a070e0d48d1682db1c0437f8147185630b42c481618b561592024c04917a61c0427584e509be051c6238c4b0b121b8c7be8c4c8093017401b8023203500be015800308ba1eb40a180230e020cec37f8335028e31446148b8123b216245cb80930aca106460085ab18a608ec11193d115e900ae011802f00561c0437f814717022e142d585650b1a15aa015c00300922de420b8b810cb618a42f6845d0f5a008c19d833515021a0c57e8aa3005608ec22b80631ffa1ad45e28b888093008c017c037213500ae551862906760cd411f908915fa08945d24003852600ac001945900922e02001d45900560a4c0a1802306760cd401781d300063002017d459034e3e3c600402b805e00ac5738c2c805700bc149802b00924cca015c02f052600ac0a1802302c21ad42258c6302da195c5e08c6682db1bec0b68c05035e47444188c491df20f9c5ec92a682db409c163878282c300bc14983e908960f9c2da814300460cd419c8c17038605b4790816105ae2f7454a82ad18d10fa6017854b052505b62d793b8805f0a4c0178049806e01741f487aa805f0a4c2ca802b0cb215a40a1802306760cd40178b790382170441788270092074c5fd404984461112017c293005615a40a18023107e1f6c0b68b6921762e1c0178ef91062411c23f86e317a22e22017c143004600bc5b68b6f16fe0f9c024416d8286196401181c102d91f6e2da84570fb52a0610d822321122dca3edc02302860a4c015865902db261423c897a82d31f6c92b402b8286008c38086ff028e51640b48c2918a247642c48b97012615940158c010b2616ac62982230dce05b45c046e7834e013c7cd41698896008c19d833502d2074c23fc023035207045b9816d87d23f6a0b4cbb50dce050c01187010df605a462d93df1f1a11fc4bd41698286411c4188ef918ca050c0118a8102da05a42a8858d18ba00bc5e38c4705220f9c7908c1527020122540c32f09be2a02632c143004645047c6801f23c12ed60a38c2b0b1207460e8943c8dcf050c38084eb09ca137c0a386e72762411c2c480931efa4eac63286b50dc6318a373c82f104e051c3738c5b0b12024c6029037089a2eca373c8311df215b40a180230cc21b9c54e83e707d2311c2c48d89176a104c01383a88dcf20bc41386e71f1f008c798c33b066a074a373c02306760cbc19a823b0dce19ec10a8c0323ae088c2228b828dcf050c0118c0b0446111454183e917150a4ea2c8c391e62516461c870109d61bfc27284df0df6051c2c68f7d052631043738c0e9f1b1c0437d94c69e6330fc784c6e318821a7c61b4baf8e021bec337861c974b2ebc0d48ba49b131c0437d948297b720ec8094bd98d422a7a5eac6e918212f4e2c693e497a31bfc37e85b1058e1b625e2c6e3170d2f0637d86fd072a15143aa4b6f808243925b5cc5915131b8c6354a878df61bf48f8484b84462a0a2a7c53f0df61bf42a747ad804613ac26f843d23b210ea2a7c67d0e9d050e0a19459079e153c8228c288a9f050c1e79045080b1bfc37e8c2703a2101461841d18dce1b8c60686b5185d05fe2ee86590bf5050e0a386ff0e02050c2b285ab09ca137c2758f7d012607441e883d5079e008c19d83350dfa05fc5bd8b7317122e141e3844d04862dac11581a9150e1afc544417f80463f6a0a1c1d107a20f541e7802300923f6c5bd40498b1a16242b68399089a212c024806700d201745b78b7316fe2e0c5c38b6b0b32)) (q (ReplayFast.packedGroup 6 0x30ac0ff842700062fa48d18b788dd3137c275843b0dfe1c040a485650ace2f443748c3b187e31043458c3d0006376c0a083990bba166c3ad88390f3220ac3328b9303663f8c5bd46e987a6018421385a380562dfa213c32f09be40cc7f1811e87e308045c6421d805a00140e685d90cfa19d403e4005805a1c0419d83350dfa08742138004843b169422c867504721952002c5a500560fc48e48fe106761694001832f0422176432b84df09d6401421d85a300ba00147f1800318922fac5ff8c4b172a0674111821c8b470cec19a823b00060cbc10885a318921ba461b83d316fd1ba63748fdb03fe10bc4258c028dd329f42178fda87e300ac37d86fd03ae0fc4624800317d62ffc5bf8431188d1a9e2e5944a8b47000c5fd8c2b16f22fa4616843183fe008a217c19d03662dca213c67d17810fc633c83950ea10ea60188ef91e46074c353815482ff1614356402d80062fdc016817f036a31620bfc02d23362f340cd800317ee0cbc19c85a51fc231ac151827902fe30cc24889c082ff0fcc627402d8b46313c1d4802d18b216947eb8ff507e62f8c5e681d7020e2e2a016c3a9189e1ba463685b5084e00b462183d717163fa45b5402d989e0ea40018bf70ade1dc45e6802d0f3a20f43748c6d0896319c1f8843102fe2e7a1f8c5b507e22daa0bfc00317ee15bc209842f18c2080c0bf471180ba4072213c00317ee15bc1d48c4f0dd231b427584df084e2e845f18baf005a2f3438885870eba045c2204baf8f32209c7e886e3181631ac0a4858b012500b60018bf7005a1bfc37d81551e0609c47e18c6a9743313c544c4af0989109e5db8b8b084e2f8c9ad877187521ba463690731511109e1d48c4f16aa43442258551181611346338dc7177242dc5cf43a9989e43bc5d08b8b084e000c5fb8c330af600c46278d7f18b23f5c5f1804d00de1e6c3b881ff1df231841d48413189e168c2d287010df615f42e891e7175e189432b8c0b18ce07e481a4d7f97422e2c621842700062fdc619857b0062313c3748c6d0b2e05b4335900d181620cc7928775095e01bc0268be29743109c619805d174231645db8c4300062fdc12d901d173d2ede02e800317ee112c80e8c671afe2e7a213cc3300062fdc5db8c5907aa0f445c58c4300ba112c633901d173e109c2d98c0b0cc23e1e1119116884f017462785a3203a2e7c3748c6d00062fdc018839902822d542268be3177201448128bcd018601fc21387a71fa241a46054bb79866313c5d08b8b07a643bc6214ba18b4a30cc2d1800317ee0cbc19c805d03ae40cc7f08bcd05463e4463546e98d3e313a2d1c5a3183e1ba45de8c6d0dca46bc63546e9983e1bec37e8c590dd22e849df8c6a8b472edc2d985a31716307c0858be316aa313a5dbc33506720b6481d82d68b47307c62791a7239646a40018bf703620cbc37d8339235e31ac14e85a3039e3e1c54945a38dfe0cd437e833905b20b5c2d18bb6a35f1bfc37d91aea397000c5fb86ff0df609c413a942318d546a68d386ff0df646a48d7c57f0d5946a65de8c6d183e1b9463551a7989e419c5d08c588daf154436b519b8336000c5fb81b3033a2e2c9228c0aa2ff0bdc63451718c8248c28adc37b27cd450619b832d0535445e0da81fd239543fe311858708792a3617e83011519439666894850e393f4e2c491b09a0300347e94cf99a02439467c841719e9439620d841d1c89340672f8d0108323932862c7bf0faa0adc18c838ca17f1afc66050b18d7e4482854c3e3044a32a284dc51b0e6142661c08736a06f0dd481b5097860a3cf2830c50d2229416e1b892d49d670dec759505786ee3b82820d0e31d113d6e39f8f5aa06f0c1486a502386e6487a80dc3030de53d361ca81e29beb3d340d881b5033a37d27fdc4f50a593f6e0018bea9f371d943854f8f800607fc6ed4f4386763d0a7c6c4f9090e03547ee4c97836606740da8c969b7f36fc0d38c88950b0d2c5424f8b9bd206a46e44f6182e2078a775c56d006206d47754f4380060842790c37319513b9e8b8916e9db7000c19d832f04213ace1a893789b1304346a34ce7868644fa634c2831d664662632c4f52339105620a8ce098b748a4231921c983b039c83b4c1785f21a8c35c915a982b0d945fccf6107192f7613d92e097b31cec9904bd3a162206a5e3c60f22592f1606a92b48af30c142bc4bb5903214c25d8d2e9072d2e961ad86110e2d2e26089878b0fa20e325b6c28301ce4d6257ac7490c22453a573c61124712a9e7609198954743fc379486586ce219254ac35d023d2a161828ce695030d0c962429f86960a7a432c33f28ae516a41fc26105d61b0c883482f8d820bc40ba8df68fbb4854818429f84c60c1414f47db86864c6a3ecc263060a0dd416b4125814e04923d6c37119511eae1b3921a8f070d04962478189fe146c39e85468ef33b6c908477386ee3e2a35ac57526cd19960ff91ea815b1e04056465b870251022fdd055092916ae28f84ec8af30d2c9cb4559806221922a6c2990425152e1a98159262e3b322a4c26306a6445a15fc2bf10d911fe2a18e4888df0d9c1c6444580664a7a160c2c120b510162a885590c410fa62ef854d0bf50f9e02583d700dd0ab62b785c085270d242fa84f50e15096e20c91cc843b15e40fe90df2189075621785850765074e01883aa83a3) (q (ReplayFast.packedGroup 6 0x9d413c8bbe83a701d47e081d284b7298c1a48a2c83a700b400281d3066a0ce47fb833b09d6139419a86fb0dfa096c3a786750cfa08ec42c845a84b71bec37e8f73001e3f5409d80790d4e1d420e9c02d1fe2001419a833903a62ef47e082d683a713a427284bd1a7905ee33c861e80eb0014016800300ea05ec0ed805b03a6407427584e509be13a478e41d380ea000c0bd90bd03b505ee03c807580062fb460981b1065e0ce45c081e3004a05ec14e8c5504ea43645478799104e096c03a8c2907a63cc461c407580062fb403a8a7903fe07f40e9425b9702000c5f68c13036230040278e8f04b6315a0bdc00303c62e045f68c1303620ab461c817b12f50ab600181e317020cd419c82ad1e62096c16c42ad8006078c5c08c13204e096c6008c570556000c0f18bed182606c419d833502e60ab433b8c53047621ca156ca87188905ee1e9817b1851096e609903b2389074e5cb900f18a1001600281d3005906a600181b503522f9210ec003036a07045b841d3872a151436f417b8dfe1beca62406f96fe0f5c61b403ba3261f3a002c03b000a40bc02e8004805706d40ce8c00804322c445b82451165001601d8005005a000c010806f028200ac5f681ff18a105060018b7103fe2e0a015c02d000a00ec010806f00ee19ac00183d702822fbc2b7802502da300c4fb85b31e4a01a427284e900561a0a0a0c07707ae070433580030ad207fc0a081dd17ca2a740bd868308b22e8a0a0c0030292024c2c58bf30dc62f445fa40779f1e30ea037c00300ee05046ed8b7b036a00940378816828301dc01080750b4619ac00184e509d20f5c0e08a7d15a6077434180691e4a16cc015c6451e2600ac16382c5097901de03b802100062fb461c8c51170219a42ba81b3004a3dd43ce87b50fea09741c58c5f082611ac29486de80ef008403a84eb09be110403e8077187231448d08b9680ef008403e84df09d6110403a800300ee05040da821d17062da420d81d314fe23942c5809303b908761eb899283a701f44c983d70ad505060018bef16e22e3420d83d715a101f6001807d07e22fba03ec1ff03fa2e6203bc0031bb62dec5c981b513e601be3cc882700ee2ff40a480930b1601ba03bc04f1695008603a80030e021bfc37d8587201e187c31286570ce229bc0ee80770042376c5c98c3d1f0e2ff2010c33b066a08ec03e81a9004101f60018b7317ca30149a98b8e8043000c2cc807d02822dc45f88b8d07ae088c01086e6828315bc0fe814116d101f653e8a7707ae088c5c2407780062fb45c08b9718a6300464b81fd0f4901d6001833b065e083c8078f428077001401d844f005900ee03b803b0dfe1bec784817f187d01be61f86e30eb500ee03b802d00060cec275832f09be1bec374803b00de19c4388843d237901be1e8800300de2fc40da821d006601d40398c0500ae361c5d9406f80de000c3b8406f8b2a0f4433587010df606d412d8eeb055a104c4188f2323d607e4312858500de3e9c03e406f8ada00c479181551df2074c3528b9c807700b403b86e907a215b433580030e020cec275832f09be1bec01d843d041e189431185850ce201bc0e0821d0b2a411c68b8831171a0ea45ce421d80062fc412d8b9a80df01bc5c2403b805a001403b86e907a219ac37f821d007601bc5c282bb0ad501be0018b71036a00c42b687010df616548238eeb1062104c77c8f2303a647ac0aa81f90c4a16143528b86807700b400280770dd208741e8866b0006009c0e0803b0b2219c45f8904710661dd42d9806f1fb601345aa8bce8b230f444fb403b805a001410e83d10cd627dc33581c1004e0f442b687010df619c42c88595208e3bac418883308263be4791877503a647ac0aa806f03f2035402686250b0a052427584e508b6020c1d48bcb17be00ec68343a98df60ea44fc45918292024c2c28c630fc2045c5e4421d87a2000c0ee821d17ca06d44bd421d87a215b4335800306760cd40d48a9d0ce208ec541822317e22e14018816c82830f5c012816c80ef00140168003067613ac19784df0df61bf4108843b00ee30845f48c29185619ac0a0857503fe06d42c88ad515ae2b444718a7d0bde106c5c8821d03ba2de45e880251862205c2cb86bb0ec508760e5821c8b2330a40158ba6843b3f8c5fd817b175101de002821d09be13ac21d800306760cbc108859100ee165c2cc869f0eb6105c56881ff17ea2f445f2475b98822f445fe469f87a22e9c34f8c408b2300b4002844f8056311203bc57309be13ac21d800306760cbc10886670b220f441ea8ddb1f1e2dec01881b5102e01743cc879d104e20f4227841d17263f8c0198bab00ee177c0e58bfc889f3e3c53f90130396113c2ef8bfc8b23000c2138ddb082e27ba213c6670ae600c40ff90b2843b000c37d8c3b17de314433580310af606d41e8821d084e40344188f2302aa09c431344278b2e16641fa8bd11805087662880030e021bfc2c88c5d043a164c2cc85650292300a10ec00317de15ec018900d10623be479181d30d4a0552002c02d00061c0419d84eb0dfe0cbc26f80050292169c0e685650bb247247f085810cea19f4108843b043a109c374875b0056311a3adc0030eb61dc60158bea8eb707fc53e8ad10366105c20e8b7b1fc62e4a374c02b184d109e03084df09d610ec00186e917d2) (ReplayFast.packedGroup 6 0x51c418888b17e6001463581510e9e0e543f9888080ef00ac2ab856310961bec3578077106231aa03bc06f0056155c42586fb0ac21d3430f81a902f615144a5866900ed06a62ab85630df61abc4188c5c82f7155c2b186fb0d5e051c2fa883903fe2fca037c02b0aae158c42586fb0d5e15843ba8c6b02f61d3430f88ed18ba19a4037417b828e00ac2ab856310961bec357877517e60524603819d11a223bc37e88f118d6001446e88eb0e9e13d428685cf0fae518c431830910e23a5c46f402b90960cbc37d802b06164a02015c84b065e1bec940802b10960c140d4884b02f61bf4456417b8ac61bf42ae86d90aae174c0a4814702f6302c0ce8bf682f71bec2b085570292052c0a3867502f608ec4588bf117ca2fd411186c111e922c60a4819d1812300c36081ff11bd00ae425832f0df600ac439928103530c140d448738616518a0d4c32f0df64a0446a85630dfa157436c88d90d820e54636402b8292051c0d4802b17d9212e1a78ed69087373c0fe8cf0907b052c0a6834d067920e648586a3129520c645486a3111520ae28c920c902f098477147f58aee21bc3ea90e08fe7173ca3147e18df60d7476b47b59ee60b723cec7571df51dd646e86a311dd138e369903e89bb0ca416b44d98bfa137439b84d909c63bec19685ea89bb0ca41998efb09ba17aa3b8d2711e951d8e36784688eb70df40f5823f06b20cf4134826b09be025c04e801c8c87190c39c46e983023cf2373ca1f0d82275a353c6e51d0d19de9ab8995133a17cc4cf4289851232046c8810d1a890a261448c7b02163552144c109020e32720dfc23f236208e203ec677037e0ddc1a583970d4e01f410692fe80fb0ddc1a586a700fa3b1414494f68d4f19dc1bb807d1d8a0d2c76b81eb0d4e3ab40b3803d22951a9e0df8677041a0a842c2837703d60d2c94886ac8d3f4e8459c467780fa3b1c1bb8ec503d60d2c766820f02ca19dc97780b7279d19ee30d874e8cef0d2c0f5820f06ee01f485c858925223b5c9ed8faf00c2415a0dfc1eb00fa0d2c1bb8117050e0cf20bfc17f0cee06fc0de8c8c8cef05fc6e681c1191105fe0d8941a80fb0d2c19c86fb0dfe000c14e807d02fe3d0a03ec34b0672000c14d811706960ce4001829b01b60d2c19c8003053603641a5833900060a7437f86fb00fa1ab222bc23f27d602ca03ec37706960ce4001829d067613ac2ab94ed0b0a01f422b9387003a02dc04744578006115c0f189708bef473c09345ef8c3649a22d8c6f509f21d822d4c1f321e9135627b84d48b47194c7d7459983be1cd22c8c50b03a915ae35284968ad31b3c36485648a9f101c1ae85070c363b4c051926b22fa3bba272c61b24cd068676581a1243d137e0f582391daa3f4c107446b83d6025c05b914288d3147c398444f88ee40b221dc365084f4d6409342c788ee1e0215dc73d06ae1c6213bc51b09fe1cd40ef87368417039c9c541a18ffe1e4a0bec64d0c8e1592012c0250342013c75d817c840f081c105833c84e7069c6ee41df8b523d7c77d41618bc205820eac4f10a59074e28a81b883870ec404f843c83730dcc758887123aa1ca405386292441067e1a1904f02db3b043ed41438a461034323845a810f00fc66883bb0b161c7203ac34b1761012627a850d243614b418b94e2805b13d42868f9a800b00b47f88004805f13e47ee400580ea0014024802f0292024c2c5814280930124017814900ea00140018beb1822309c0dc8093010e1fcc41890471892112c61b866b08d2050c20b8585188d021e0018beb006230440dc856f1e4647ac0aa819f0b0a07fc623406f8a8a30fa024c00500ea00bc5ea8c110292000c5f58c4b0ade01245d38c270126112c018844d0b0a31245d68c470b2a19642ee8d1910863c8c0e1404982921c0437f858b0aca16c4024402f80ea16d40028003005e074c0ef816d00de2ffc608808716fe000c19d84eb065e139426f833909d20f545f58c4b184e162c83981d51b8e0a6c5e18c47042e488c139820314f1021e00185b503be2dfc0018339065e1a7414e802f17d600940cf90d9010e1e6481d88271fca2f5a0b6c075000a000c0e986fd0df600b419783390092050c13b816d07e109de839829b1f89050e0a18c1082db000c5bf8beb17fe309c2b780250b32109c0b68c470cf630da0e9c005000601d42da9094833f304413a8c4a810f0ce419a82d918222ffc0438c4c828305040cf8abf0be62b020cfc5f90bea2c520a0cb17158617dc58e4087833e2a2a03ac075000a00b40018701067613ac37f832f09be1bec0e982bb2846021c2a78be10cf2084422782c7028211ac13b8ff5087615a46ed8c0f04ea30fa2b4c5690ad60f4c6068275185d15ae37d8a9f14fa1a8c0ff8c5c8ad3000c5f48bef07a6105c54d446b80060cec1978211151e29e403b83d308d607fc8028be888d74014615444fa9aa4d420a0c2c700062dd45b8814123822e1a163c003058e2dd40d88b70858f000c0d981bd17cd021e37d802d000a1bf404382c70b960fc63a883a9827a1d3a163c6fb0dfe0aeca1180870b0215f42ec867d1fb60b1c60883a9170e30bc1e98c3e875306c413a8974858f000c19d832f0422311c37d81ff157a29f45a681b118310aee197833929da021ea25855d010d0ab6176940a84ef000c1568be717e609dc5dd42ad9f12)))) (q (q (ReplayFast.packedGroup 6 0x323a007c021001d006e0d281b1190d003e00d800f04a2223a00dc88111ee006a47ec27b242d008601088f783f2003a0bac1751b1d00a603f802891eb45bc7738e6d07aa32da479c0dd01f923c60ae923891df060c05e823c91db140c38e48eb8d0e178434448e58d7e52b487d48e383c200dc0ed48e185a20b2c19e48df8e1e3fe246ec26922a109ce034827291b709247ba48d98d6a07fc86f485789ea1a8c42b87d691ab0d74a7b48d38afe15f438a42c5801a002408142bd858a0af40684153883615d40a9928b262123466ab8107193d227e19f889e91970e049ee488d86fa2232103c003040d070e28281c282570dac09548c5867e45fa460c50d216122ee19892dc84e7000c855404f809e09ca26cc73b09b122de1a694208c870e14321433b86ea425a0abc57b02ad0526199833a8127052404948b18c0e49ba456c00317c922a60018b709147000c5f6489f85ca464244ac3551b7122369f593d28c9f0044327488b8a3a43b2443c38526c1220ea6890f090fb494477b484b86d65252418c2f31d491fd617992bc8e6715f4399428d80060a323f0c38126e90cee19d92b88eff147c2b487348b33147c2b0c35106f609da2aec26b0d3509de39f85991eb506a6769861b01464aac0a6cfdf0425052e053851d2811051ea1887cc818307aca48401997f214b200ac73d04ed003e44185610aba05240a5814d0182003c1a69181002a051c30885570caa0e4c443801902f701dc6a082211c2d051e1a69181028e005409e889f0bda22a444588ad068e00b20a3c34d0296051c107801502f606a40a58147069a083c0a48137022e52043fa838f072a212c6058221177106a647a8901221a04dc45b417b829a051c1829252802b052c0a686fd06f60cf2007c883001e0d648c0400f8182220c44781a906be1dfc2f686110c26221c0a4800f002a051c12588a9112a22041a184fb0e1605ec43787d5071a0b8c03981d8835306a43bfc887049e228a2abc6fb291106a62f686110c2622540a5814d03520d6419e41a98dfa0014418888702f7092c4548881068613ec2e7870b28c621bc171926c81831f8444181490296051c0bd905701820d3476d820f0ac2155c32280a30c3905ee4478883060215842ab814b028e1f841ac9181041e028c30e817b0ac2155c3f083592302052c0a3820f014618740d485ed06fa0e0c3bf88b106862544886891a8eff232c46088bb0fb613ec3bf87ce8fc31f841be838507062234456910d10f922ce1c2833c916305248cc86af0f9e24c44a88eb509f6527a357c6af2331089e91d91d4812b1b041134029805202547ba489984c250fa439c19d036a383a41ecdbf033a06cc648483985ca098413f413386b62b9a060c3771079006600a801902660302418c36706c62402417c62d25ed1fd60a6814706a60a6a3f9c4f518391f0622c92748eeb45342a346e9860e1ba23afc51b22bd1abe3e68eb110e201ba2b1c4f506860be455387d686f33bcc0d6428f8fea0c7c771427d8a1e3d9a095c0e5271901be8ea93fb228d00ae6618db3020e35d200dc12b04fa0c1c44688830042223c00d869d00de22a43ed87cd0f9e3ac475a87b7099613d47b3802b10f901be010888f025609f400d828f052a003c00c806f0fc109f600d85570ac61aca00dc37904fa006a015c139113d006e43e837906ca00ac00d43918a1e3fea00dc37902560b8c007801b01ba0e4444588991d9e1a9406a88a91ae2187e2a1912e8723008409f402b86f20d9409582e3029a051c18383550546034c1c8802b0c3e0394357893518ca24e2357c3651d9e2514287843a8c3f2444767891a805744bc3f0802b11be245c48883410a1e30540ea402b8042187c39d83850055187e8868949127a13c48ce439186ca223444c80e51d9e10ec4548515065e22b21bcc021111d0cbe39e912e80df141c08f806f01490c9e1de848e80df537403783830ebe1d1c09f42f186aa45da08dc11b067909f6010814b29ba3c2c03741fb81ba45da0d4c38502f705240a591c682575354a318021001e005403985cf00dd03f62838a9480df223c4418255114500ae01588db11ee095447f402b8056238412788ec8057091c1248922804300ac1bd88ad0ac600ac1bd83750aba1b640bd806f06ee0de41af8149002a006c0d4830b01fa008428a81fb11a61b040728d8d0442088c09541fb8292051c36080e51b1606746c641a98056158c1bd83750aba1b640bd8377029206a413e81fb105e234213ec149028e234c36082f11bee06746e841a9a9aa01bc439800f002a0fbc039417b80560dd4446406f80560de443e806f00560dec456406f80de00ac1bb81a902f507ee1228880835300ac1ba835f111a1bdc08a888b11061b043e0417b91b60dd41bb88f511e61bdc08a80e502f61e44a06417b86ea0ddc47a82e904c20d141af87b904fa0c9a03bc2250446349a037c69d00560dd41bd837906be20c40e8806f11e2237445988df11d61b04744949710ed01be418856300560dec1ba855d0db21a74897837906f60dd41bb869d03a201bc3a4839100ee2534124890080ef01dc48c824911e901de28681470d8205ec1758c1b00ed05ee4798249121501de360834505d61f240fd8dd080df2524462891711fa24241a281150a2a079c3e4402b909600ac03780770aae158c37d86af0dfa) (ReplayFast.packedGroup 6 0x1ff424f84950d72035490c890d026e2b023e3c7970a161274278835d0a0e04a41cc839d07360754261881910361ff424a849301a61a7408f88d519a2309461187ae8f2f04a4450427781aa09da3c6c129073a0e6c08a851301ce2b5440688090f2e049c19187c709e2228238ac2fd0dd9187e1cc839d0c3d04a609e81288a130f24039412982522242240d42d093109de3528498825309dc44b8509114a04a424088b48a1309dc44b88b50a9e2212240c407090213f4307874728924ac438a803f1d79047620384fd0a3248cc05f92210ca2047425a800509d9135e3c687e6858f186c98e42778fd209dc3a082c70a3611ec280854687b71d7462f917684ef04e413b88a5113613dc1638129122a0f6c4958509117d0f6e48a82c702520e641ed88cd0e8e0d74897917d1ca50f6e46484f706ce1bdc1cc839d0736045428a87af0ec21f8c3fd88750926125491a83db09ad2326467893f09ee09dc4a782c70a1224544a945098a0204540948399073a0e6c3a3835d225e1a748be8493184a1fec3d7850924190b1e163812909890b1e16388af0fd2224c45ac89b122a22aa449c741065e44b42c285fd0ad23f323f4c27711490f661da83b3001202ba163c3d9058e0d9c13b8399073a04e446488c321ce1d1c18084f7116a0d04897838d0d3a52e23f2c3b329a2107e2c5871487b30b1c1ec891511350f6609c88cc858f04a428a811506ce1bdc1cc839d07360f6416387af1536135c3e687e30ff621d48709235120a240c249849507b71b8c08383da87b314040948515022a1bdc13b841307320e741cd835507b21f343e88eb10f5e1d9c98f84f709f6244c49b892912760c043a3912d0e32534434e8e230de60c1c2df88d687b30d9c13b83d909ee13ec49b893b0602439c1c6834111cd0f6628a811506ce1bdc13b839d07361ebc54d84d710c621d491a83d9126e0c0447d838d12760d0487388e687b30e6c1ce81150f5e1fec1aa85010732124c24a869d02120f642a1871911550f6608a839d073613ec8ac894084ef09dc163c4f7113509de13b86f707360e7448f8515022a1ebc3f48a9b10ea23a48a3427791260b1c45588f911260e641ce839b04ee24fc2dd84f707b21f943f587fd083e124c2f6869d11a909de1ae86fb0a0204a41cc832f0e7a2c548be912d1c92112c84d85af0d1e1b7413b84b891f3224c1638129125a24ac1ae8925049e23e2163c39907360b1a449c12908c2224a497c0d51711221612a8884924f112c72d4925870a0052163c34309f60b1a2d8c3670b6104a6094891f827221fa3e5c319106116c61ce85110d7e4ef487d42c78be61f2c89f41b985de3b3a094c1b902520b1c2d8491d86ba00522d8c8af0dee0ef42d8889c91d30e641cd865d0cc6107a0dcc1b90252201e280844e89af04541ce839b09ae1e5c09341b9915624940dc8515027a249c1b283011d9e24fa0dcc13d037116c647488068373249448e81150dea247c54d84fb07360e742d883010371247e3e78301128124764938115073a0e6c48e83730f22487c1de891e83730d0c8cc87cd127e06e4497494186864662403c115073a0e6c2898761100e2b52499c3011d9d24963a2889106ca0c04767889a923b16c448e491587320e7435084f91f0a4842483c6c306d603b47ac48e991d22a5247dc34306ca45a2094c4bf113a144c56a880d0f2e0a0c09488fb120e144c56a880d0f2e0d7400a835f243d241e09e892691f7144c56a88e9901a1e5c8114129897e04a444e851315aa20343cb828311d204f448e48e9822a0e741cd85b1027a249230fc6a109f2124a094c4bf10ea1e443e788070c3e132c56a893309f2250437d835d027a247c1b28f67060204a448a8b151286519c8a39199120e08941a088fb1d8e23a230fc4bf0c3e144c44e461f900e1e4408a839d07362b544998ae71282187c3fd87af0dee250c7b3891506ba2c561c080148c3f0e641ce84930d3a187a573c399073a0e6c37a86a11ef21f1a56ac39d01ce128224dc34b1f41126624c84cd09350ac6158802495a3045ca5180dc8e4f148c393428d840a0a32561c0b302692b0613d8758954f098c1839303221e007254fc1eb065609a410891e51da92a361818a8c844f3ac44388226953b184439d912c95370e6c1ce8760952b133426586bf093d2a3e2bb802f10da133c40081d49517018c79f4a8789ea431c744472386ea3efc8b18181066e1ae4391823a95071844000912c801f0dec1a88503001d29fe70682b11b6529f6020943682ef0884029817684ef16142f18564801f003c13b4561801e15822ccc00f0b311dfe007877e8ee3003c3b84161801e05820bec00f02f915a6007856883bf003c0ef4015801e00523adc00f0eb529e60078d0694ef003ca254a6f801e32f243ec00f10f927be00793ac8847003c2114951801e49fa4a6c00f2591252e00794bc9293003c7be40ef801e03ba4a2c00f27b519260078648927b003c9b94939801e4e4a445c00f111524d600792509263003c9aa47e1801e1f82491c00f1fdd246e00792be8167003c0594919801e49c248bc00f224524460078d248c73003c31c490b801e4962484c00f23192406007918891ff003c8ca48f7801e461a447c00f22311c6e007871a80f7003c03d4565801e159200ec00f003922068038718836306cc64c4021834e)) (q (ReplayFast.packedGroup 6 0x285c1ae82b513ca266404082e51426249485242eb9e0226ba172c529056a418a0b9c999056a27940b982c784aa28520b9c2c714260ad44f2899902e60202163c999056a27940408255142a0b1c4d783850ac62f744e142c7856a27941238998856b0204094813d1426143c0a28a151332285c27a876505250abe8ce89d482e71d7c8524145a71e0202075c3730dee04547588871055e1f12040ca19010226bc28a8115044e03ac4e1817313320d141248247048a079c50a89e51302051450b83510e92513c3e489d482e705cc4f28081135e286411387cd01d6270c1b990e082e703ac4e18081135e286411388190a2a0dcc0b98a17055a28541269149130221dc43c87c30f2a475411082c713aa098417586c105690b1ea60874b142648fc29889ff08ba0b1a156c6110e9244b20b9c0eb138602044d78a19044e05164318577141103ae04089af1432089c40c851501d6266412389e5027a0512075c081135e286411388190a2a03ac1568a15049a093c316898113ca4bdc06f81730616098c1ba935d206e40c40c4902a855b439c0a2c803142503ae04089af1432285c0758a15049e18b44f292f7028a05ce07289d4828b0ea454240eb810226bc50c822710c61f341b992d313fe13ec07589e50686092c1c6949f262a260417192de81d7286404089af044e206428a813d0a5a284a040ca19055a02044e180eb13320d1443a8081138603ac4cc8345028a2794128898105ea275417286af02e61b0444f42f583020be43574145938626641a2835d0e9204f44528981294a05442618de681d702044e180eb142a22f4457888481d7270c1ae850721ce18440998af51426235476a803d0b1a05bc4f2946728e61f343bd89d4810302044cc80eb142a09544f288a1110903ae040899906ba145407589e504a20d044c0862b11862752040c6fb03d63b1c0a285ef13aa279417a8a1505da020217ad0e714264dbc8c242ad9432285c15682f490eb285412a825313ca22944c042f593320bd44e183490a2a21d44f2825113020be446386af0302275243ac9c3027a284c27a888885eb0bd450a825513ca21d444242f58a2a0bd44f282511302231c4ea862b84c60c1c97c42f590fe284c27a862a855b285c50c88bf13860d1c45589e5055a07ac1b9837d28e63c6c4c087cd05ea0e32455c8ab110922fe1ac8515028a279446389d528e622fc4c082571429231e1a188c39d2e3aac98d48bf83d60df47638eaf25223b6c0c68916855b0ab44ea48bd93ca020412b82e5130251cc4ea48a586ee457445248b98a52418a45ac3cd0026123a457c3770a2a07ac2f78f1b13fe206491f48898fae3ad444448ab89ea0ddc0f58f1b284d229686d89d4914318ac44ec4f1141103ae3a480ea90eb05144cc829310c63ad47588875263e275243fc34b0e9a03ae07594208c570dcc8c29077243621fc4ea414580fa03ae1828144810309544cc81eb04ae260410d947313aa02044e18ecd0a2a028c4ff82ad1ece0d0c7588a171032227491f8a128103145437b8365022a0cfc13093f1233217dc31587cd01d63ac43e2808123a922768738a15049e26bc12b898128e6051688689d4810302040a2489786b2225c50b8a9d124a285444dc24f135d225e1b283011d9e2822448c3331bc922264e187cf1036519c1c889e5110b04f450948758f2221d491a940d10ff1ae4406c0df206d200e0ea8a088fd30c0400c47e787021b4c26047e38da640da0a2c1451b091f1e2c583b28f83191c3bf47af83e203ba3cbc30500f91e3624492b68e2b1bf439b832900f613b42f18efa89b318d426c44c18a46130230fc80310710a3e17b828e8bf7148448481348ba71f0483e439da2f2492a1ccc3790ba5027e1ae878d22fa1c5407e40998132027c00e41df8e5a077a1bcc57f0afa235218dd101027d02be0578797063604dc1bc88c309e214341cc839d03aa46142fd881b117a034c06a87fd1172124c34e829e86f31bdc30f83788f1b010c839911111a90c6e05787971122143430f8301063517ee1cc839d09e217ec0ea47618e922a1238accd111a902be057879689030cfc3528481071902be057861f89e2226a18ec63b0ec502be18e88ab015e141c30f8599115d187e44888af06020c6c287887f288e229430f9447114a4acc442461f849e2222057c0af113904a62838128863b1e5c18e87030c3e22d444845b1870e1b4c99444c18e6a1ce432087588737190c3ac4379873a0e6c08a850f19c10c8624580f101b2423218ec50f022a0e6c1ce86f509ea1d8440d8ffa86370e741cd852d0642206418e831b0f5d0c8e27a83790fad0c861ce839b00320c841918ce0893f1afc38a40af815e226a24ac523001d04a62918560815f04a43c6849f015e231c09481370b622482043c35d0a0e021c07e804323ea0eec2c388d4815f127c288849d02520e6427887c7015e308c26083ed092a2dda057c49f0f8e13c4288849d02521f8c26080af092a2df23f1c49f0f8e13c428887e3092b14b41cc839d1032206c40287fd0942041c24a47e387c20f945be40af80ba02bc7bf47c789e2144437b839d0736338230fc13710fd127e3c687c7093e04a43f1861f118d1f8e09b87e30c3f142c30f81d48fc704a448a89208c3f206c3fe861e893f04a41cc839d128e254c466850b09e2075440c881b100a) (q (ReplayFast.packedGroup 6 0x3545128a11151e272a50cc33724a9285e13182e094131eac7ce89a6826b153c2948135027d181e30c86070ac9259e4b3801c826b04d450444418c4e3e5c74841358882360429092ab014645ec06c898113ca04d477f833306be41ec4a683c5142614a43a98a15099234ec90d8ca91c1a29fc11589a4942b27b45128a11033e2772509c4f509e2283a220c529027e1104504d2ab0146141422147a3894e40f2220d2ab0a5204fc8bd80d91235085e30d8ed30f46085a21ec43d24161102441c2630daa4a22023c16506b2047c26d83210a4212f41de83c71106011c03c8aa726ca0d6408f84db01fa12f41e493bf0846059415144978d42125a4ffcd6d1b560424716488386b245f4441490981ee24247d1808e851703f406d890d1f460a2c2ab4953812e254a49fc93f123527961c18ac293ab035454749c3877a0012221c521080e0ef400284ed0912122c79d84430c32181c4d7c3c70ac9266613a8de6930303dc096890912cf3e8c83d4953813a2422494c1eb1251253e01a80fc928f037400e809701f9250e44288d4925b141c37d892d127f122c81e493b89121a6a49cc041042524de7f5839c925b243428386fb123624b43ab912d0c2e1acc244903c925b1844495c09d02b6084a494c359265504ce0f58383121a04cc2ab869301e248ca490c33f28f1227e8a1801c8b1b025c44f413386b207ac1be87c502661d5c897912d0c2e1aca099c611026623542c686b2920713c4481491f84d2155a48ac05d28d9244e5a08b3b0aee2c2a486d12f11aa18443ab490589e213cc52e490389e62d5a47dc95b150e257247cc91711e221f2474c4f312d6118c871906091cf083c109857d1c25205e4e889bf05d30ba440b468b923603dc4848fa30d15235e3608fab1d1106c60d88dc8919f450487b82a0919b056476682130e1e2cc2464c2c10f8a18e411d48c78026002406e48c383ee002c06e48bf820e356245ec1091b65031e0f58ad1018e155a45cc017018e3a72143c94d050e07b42ab460f8d4a1bca2c5ced9031a1382240c2f701aa1202292c4071ede24e2132c60f11aa2f1c1ae850308ea4814203852521023dbc2c5826521c922be4588564915713c42798b50914b511c09f48a19dfa007244fc09d00392276a0180ee91370354087489786ba1bec93283070816098c0f891251e5d222635280d523dd192634a905288af0e140f5855706b61bec9be921525b64a4430b864908ad221630b86050ac921fe183815904c649948a0910f268247fa13fc6a501aa09fa43ac37d2269215e2aa9074905313b434c848e901f1d0c8aa40af8dfa101c81f85231a3a13b2003c007015d200e2de82fb0de51f5e1a482ea8f93191423d86850c021a1a3e2c6ff1e8105be020816e82e705cc1dc40af815e203a003c0af000d1dee8ee91111e3118062be834d116e07ac7d790570c0207342d3929b0aca1bfc160476b88ee10023b2c3810e971d049704445888a02947d990488e3715142a08e5284cb3dfc00041ab83d60d641c1924925224df431c823f08ae036496d826509d206aa345c40f26d917c617e88568ae30bb4942456b815e0d241b984f50a5e3d5c40c881b10e23ad491a87b70e161a2c2cd85710be220a22b1c0a31dd90b960c082e485eb060418482e58cb6029c963407582b23b3408b8074856b13d45e98390855f16f48a282fb0ed507d681b81f50675040e48b8a9e810302044b38139020505ce006848e820702044b382e513ca040c0b99447142a095415a424381aa15aa0b9ca1302060b944f28a170ac6090c0b989ae8487285408182e513ca02044b392b3048505ce17289e50206158c15741038102259c0818a190a1a05ca163c34d036e0c1448c81671661090e12a8998820702044b3810302e704e450941038102259c17a810305ca0b1c4cc8243143227940b98a148487279450a83670a9e27fc279846329e64b5431489af028b0e0c0f59233017e155c12182cb01960512163c2e513ca040c16345ef8e7e440a081c2f50102259ca238a1902060b944f28367265e22744d787e906020cfc91687ab230a270c40e86b913aa2a0c3c5837f04c601ac088824b01be260418382da8207266417a82e513ca02044b3824704a226bc4c092f10c8a48cc05f88ef22da040c32780c501f90bd617a8a19142e02044b382e513ca0d0c2b18a1519d227fca02889a8ac702044b3838709ea2f743938c1713850ea63b287d685eb285c172917513c90bae8278ef303a90b96040813712cd0ad64cc8173a566226a0a2c0650205020617a8a1302e602040a28a9d142a0bac39f89e5056a26bc27289ff09e6118c172907085eb05140b980810e36225c4f242eb81020bac15ac173028a020454e8a150a0e148c2b082b4828b05cc04081450a1e0bd20a2c1730102051417aca13112e04f44f24145942e05144d784f502e6020437e8391233a206c4ea8eb51d8e1f5c4e142e5814e4a4a0a2c2e513ca0abc0a282e586de13d41c890771032037c758808102e60d6427a8f670722275440d881d1d6a1d9c3eb89c3036e40dc13187d9060a07b40f786b912324ecc4a68a09030e44a41818980855f093c50a414593ca0514040856304f6270a0a2c08105d6051450a82af056b093c4f242af89ea05cc1ac8145142a02041bd824d072e260418482ae828b051445c417382e6) (ReplayFast.packedGroup 6 0x11a45bc1c1034e383a300c8b706ee07ac1a69249179229ec9be86391e5a344c30092db0d0e11e4002463f9f5e18fc1bb81eb069a2e1426f891706223b6c93c4bc3838206cc6f44b858f8a4a441884773a44e07ac0e281831e5a48e42c69469122d19ee95580a317090286050867b2556028c79680031e3e248a33dc30b069a07ac0508edd06ee3ebc3b9867b0b5a0714a348bc30ac90b061a681eb17820ddc19e82c117ae415c5bf894497bf02f405b88b706ee07ac5e48a7b26fa3fe45374bd7813a163499b826906212dee1a681eb06ee2dec37d850720792f4637d912d0a0e2f423bfc6350efd2f562648e6680eb0c2c8fb807497a739dc6d58cfd1cda381c6ed89f30b2a088c8db4bd1910222125e7c5e10b4219bc32a4bcd9eda3ed41074bcb9ada36ac0838cb697933b6c1a69279072d1dfe1bd877e978707bc96147c186f61f025e0c3750f892efe45881eb0a3a2e64a3b874f2626221a5ccc1eb1dba02840c28b991245040e0c581030679137e1bb834d1f5e1dcc26f818b17451d6e3b9818b0eb52eb60c68bac8cf71dcc89e86c884d70ddc33d8edb03d60d341de833d24f209aa33dc6130cf52dd61de846b072a01f41bb81eb069a001419e8bbf0e9e19147d79057017a040c135c4c916e9040e135818d02052efe03e834d06ee07ac002833d018e132407e809d16ea09a4491858d03161dca5bacb750d2e0f1c36c489b85e6226a5dec6d3067516ae37e85aa9777221410a49099a2a03c42fd840f12112ee62be942e976f4224960414d8c3605347694bb38a3e4c4a5d8c12d29ae0d3442c933900be126c9a68fb521f1176e2aa85da975f056c99e4bad8daa0b7216bc15b0066083c109833725b20b5c3a781890c2e2eaa49fce0b10f923ce1de8ba1127e535c479493f800a03e4568874f0a06186ca2f893e97430ef45d048f3974204dca588bad0e9e2e1c46688f2975b147422c9312975303ec5d14b7d8c36517c769839301464aac46689b90426460c5be815d17512eae19b81ef05b62ea636685648abb12242ae48cf82b2233a5d0ceff17412e9e16e82db039242ba5d1c58d022e237607988dc9737056c5cd8f9f04252e869f08a8e8abb1b342ae4a8f83c22a3c0ec4ad583c207642c1908a8c330d34109820f0c320cdc56a893b02fa456a5cfd43b04292e769468e38917f22fc6cc4b9b82b6076a5ccd4690ac92e5e1ca8046972b2e4c73486611cdd2e4e32e86671cd52e4671e82128bc7178c9254b8f82b22cc4766421d843a2e025c6ccc3034e38325c5c1ef003a104404741a5834a32625c3c3c91f692e161078b7f16dd2e0ea5894d701b92dfe10a8589041d2df606e8b4d28b92dd628e83bd16ea001419e4b7b89d251ec19e408f803a16340474b7989ea13cc57f4509877a14225bbc0f31f4623825bad47b097a0f247884b738c9a1d8a5b8c8c71e1d2dae231905a96d34eec4914b4d81f603cc3644b4b86c20d8c4d24b1d86a6498a56ac72d15a92c26303928695cf140c4f74ad5916215a2568c6d30ba52b0e822821295834bd41094a8f8b061742541c4ad0ba5259e758887123aa4bec8a3493980723dea459c5291581205e2288dc08d9f3dac1c394608d93259c04d801c8d1707bc10a41338dfa07ac45940c5951e4aaa023c529027e03140239323153a14a41c38bdd0265031629480c5027d0a2e180947c826704d47cb828a818b14a47f580c5008e41f437e85d3026612cc1de903d0a0e2b0a224c19f12b9110e502881713f9031622483bd1506011c294868b26462b4436486cf122e04fc062838712a624e42214ad18c8249d47e68f0f04f6231a345c529027e12ec294838724ea03e4260868b0a9e0c3c09a848318b63892541c4bb15052b0e29487591583120c62d8e66950714a45418507008e4a942604a8386b22a0c08f4a9b8a1e481a547c5050146101c21e49b98c0a10b446a468b8a0e0d6449e864d11aa22140ef878c88871a2c4984135860204d2099c3870a0a028c95581330885260607d80f3003924b60ac8eac82670c8409948838856285a09ac2f302690a2e1c384c10da60c3c3138feb1c6904d617e8b08826745ec4c08930808f14a409f828b142204d450384f313da011c29483011106272c099833f136e0d8c87080190f9e133c3fe8888910714a448686a90d562a3c4f68757144644b41278885136e1944783428b8a5204fc441813526de48b441287d50f561ae42948047121a0a2c8c181330d8226e46c080f9125a02ec18a94be9373519c4dc428b910604d49b7922d103a1d9c3d58367195214a4023890d0d3a1aa435583210d822a6c6c0837f123602ec04e828a95370c04379866113b22a3e1e3887c910714a4441813e950f4dfc0874883910626ec4f1813513c213cc28680470a0e1bec8c281d5139a206c6c087fd207a121412148838a5204fc09a89e109e6011c19086fb0a52243435486ab230a27346c0837f01f2220c86a8a17052a01842c680fc8aef25942bb895a942b43844e443e393c627ac2bb89ba808f011c09a85290aa60f8c6c0813e87c728548c289cd22ea276a023c5290ea60ef42648441026a154c05383e30a520ef4264812d00c60c842c68a870016036c0234a878aa6029c48d83e3887e14b440c881b1d623ad454383e323aa27b2543c96512be48444b64a8392a604fa53fca111396)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe1c9e5426b8a5204fc29487590eae1b7c8b9826b273a141c9e485d284d714a43ab87590dbe147428384b5097613b4228927481430c3c536807783b642b40f04049808e01241a6837704d60e5c03b81eb069a19ec1bb81eb069a028203bc047009209ac1a68377072e01dc16b944f058218fa16bc04904d601dc023834d06ee0e5c0f5864520ae1dcc950855b0c020c4203bc047009209ac03b8377069a07ac3e284df072e513c160c0b7017a270c1604077808e0124135834d06ee0e5c16b8077050a2f7a03bc047009209ac05f80a71e022dec2a9807700ae4abc47d42d784d601247808047069a0ddc0f58faf0ca2110c03a8bc925224f64442855305ae1a9a221c26b00923c04023834d03d60ddc7d7865114f62f442a982d700ed040e0f5810284d7011c13580490e8614a49978b7485af01240238faf0c523c8412e426b808e01240f58529088601f4182830b284a4f64135936f05ae15cc3534443808e0124294844314f62dd22b9cd3504b9110e023804906ee07ac1a685291e1a4a4c32984e30e7e029c82b8bbf14263e5c32a857308c6110a2b9ca130a62206c75a857315360c5c1b5870913b511064da9153134507be4ad915312d901de4b78a25056a272a02bc96d144a44344ed40498092110402380570e422a1453d82ad142607bc353825d0d163bfc8d28ca9014e01da345c36d0d151c86220804700ae29ec1568a13087e29fc2bb852d1032206c75a82270ae509768c2895c809309743b680490002015a353c5d512dd012602b80470e92284c2208a7f0a1a3e5c29680491032206c4388eb514f6239c3908573234a08942bbc9b5135a27544d145738aee25b212ec04700ae1d241a6839504ba15cc33c930d022e2c722b9c15923fa076c02d857325ae4e941318ba305363b340f6894c8ae705648fe889f03b6016c7978097171d09762948a7b00ae011c3a48a13088210fc296881d0ece2064438819b0cae0e2c0fc8a7f0c4e3e5c02488e711d216d433e86790b96173c379892b09921a9c1dc8e631c9e09742b9841717b61eca474c04700ae1d24509844114fe3e5c02486b90c4e14a41ca8feb1165239e654914706e22562459ce371cfd01267ce80491369227e01a914126f51106023938f00ad06960d28df9034e32920d2c1bd03490e4e02f844106e60dbc4db405780ae42241c947c18c5a32a23dac529099222ca32ac9d9233a25aa1c9c52900ae0e4c32a8feb171a1db61de80788cab14741c98057008e1954904876d06f63da439b8eb306224dc43e0465580ae3cd41c980470caa3da44bb919d026e255216bcba1230a0b5c23189d08cab25fc27886548edb26144b9897d131213cc5b54393877a14a40238393072a015c2ec8079099200148b0897b130a11942dd8cb91cba38bc085810d09060bf41798dad1ade25d44bb8bb101b62d32345c371134919564c289731312186631687ac8bab46744ee44419536017a16bc9d9230a288a0f7c959134a44344db4057877a015c0f79209008e01d4144c5290992110203ac34d00e907be2948c5b0906015c5ea40618b1a045c8a8405f92d6256482d896e80af0ef4030805f008e14a40f7805729ae413418488f280af0d341ba8309025a23cc02b82d700e501861de805f008e14a403081ef061206241448b7d0e9d0a2605184070a0a16ac2448607158107be77f806082bb28844b6914914490186294804700be2e5c030815d006e423a0aec1db078e4374769874f21ba028c30c4061878e2a3a02fc047069a14a453d8b8506ea0c240f7805f02ba06240308f47269a3ed45bf87c5236222145d9874e82bb52c4a6b815d00ae3e647da8b7f1d9a24ec4a3874e82bb08540ec81e102ba05642e3893b0aca26e43a7405f94f607bc023834d170a0c241ba85290906316c002805f00c23d1c5e688e10936071c5c1828880bf07bc023834d170a0c241ba8a7b0a52017c02b8f990baa3ed45bf86d50da61a2c3a7405f98b629ec0f794b129ae029c0238b85061207640f0815d02b23b7c49d82dd087e037c02f936f128e29fc3b688e883df0ef40f745d584320b745d78f7283df1754023834d170a0c241ba852903de06240c381c70caa1ed480e889f17211ed680e82130c2e1d3a32ac5d503de2e1436981cf030e316c2948483008e0d3418483750caa0b6c19b8baf00e519562578f3883df14a424185d5008e2e14184837511ce057401b8215111607bc36a87b4842b1b34a3a41ef970a011c184852911ce057449d85d5069a19542f081ef042a0f2480e493b8a3a4c4c93b817c91cf1474241834d0612076c473893b0daa3b7c86e8b8a9277086416e8ba9041d239e1ba934f11cd17561de85d4913f083c109833717561c3c44282d5127517562948483170a227c0c48047069a2ddc2ea90dd11ce17445c5c57d1a721d3ca38871c91cf0d3418483750e7e1b4c2e888e70afa2ea45d34b77800a2e1444f81870312011c1a6830906ea3d340ae815b16ee2eac5e0833d0aca09a45c5489f808e2e1418481d903c205740ad83bd113d1a2e5dd86cd0aca22143454bbba8ea08645dd489f808e0dd476f82d904320b741348ba901f6227a474c95911d2258a5c2ceff077a2e125ebcf27247a08425cdc3790ba12e165c28b9707920f1c039809d17350ac62cf82b09743288c2318a06970b2e5c5d04a7b826e) (ReplayFast.packedGroup 6 0xc46444218d461082336c4631365001e07289da8003001c00089aa8b33141c2cc4601a3aa503491a9147014e037c35c8629291a3fac8bc459b89de154c2cc8a0680034dbc00380010c020924501400180024e3c0038a070a1a0004003938f0b3614a4502852d0e9204dc896881912c618be7f5866c8b37281c1c9860088bf14341758a5c87270d2428682eb13f90afe3a4874316c1001e00084f30726001c23182bf03f2117c028886d1002166c09b896a88bf0afc0fc839309e6000422f938f0efe21b4400859b09bf04dc4b7445f857e001c22f839309be0ef44fc459b8a1e14b215fc00708be01241de899281c31d0c7b44007800e0afc1c980e11369001e15f800700920e4c55a8ab70be614c440d8eb51eee1a8455942bf8726001c0248677015203841248a2082e304dc79940e1857e44aa054c049133e14c440d8eb51eee1a844cb4051944244ac4ce4007800e01241c9800100a24e3c15f877280a30e4c02480070e3e05c44da4007800e04dc000400780024e3c298881b1d6a1ff440c88711d6201241c984f3000210fc3bf8f9d11ce1ae4360859b0c5e015c3da881512da229ca6f91d50d76037c02880e1141e02a481b800713911ed64cf895722a6537c406898c80af015c895898e8eff289489589a08ee72c1c8958ab88ed3183494346738efe08941118d2289ab0dec26a45ad8b5a4b3226acbbd060a435432692cc872700041c98749077a1dcc279852909aa117ca5d850d0a5a206409b912d12c2132433644d580020e4c3a483bd09aa44b429484c91cce19cc7468225089a34ea26ac53110361ff43f5881900020e4c3a483bd0ee614a409b912f0d3a44b42f684c9010e394c42d866d15f21354582466d8a3a490c1e3848912010e4e3e483bd18b614c440f87690a52120c3b984f3000213243da83951c4a19b44d983711952089409b839290b728d41d08a388cdb399c42d8e5f0cda39843308e5d0afa0f1c2e8466d9cbe399c314911f1e6e19b242dc6670cba39747308d3921151f263b989b70ee601243e448599462092453947c993420924511477f9c0a0884698477380021cfc1de938f0f6919ee1ac867a811f3e8c047476d86b221fa3a9c36d11ad09fe180827e8e430e540bf47178e861dfa374c66917251b7e3a687c88d170d4c50c449b86ea126a340c2cb295519f602480808bef0f94848446983d6378a20ac37d0dd102561b48094844f0d942fb40bb85e651fa050c0a70332490a023c35b0c221c72000c4150002011c9e140018002117c20a80a108d20ef427980bb0d0219f4345850f0aee14b457b8227169d1a2e52c917514b51a0618084f326463afc340850f233a15dc5934681a6463afc52c8ecf14ad02ee27980bb0cfa258428787e90a5a0d040238ad7044e2aba33ec36306ce0d9451e40a1882a11a433e80a109e6012431f94cf0e2614343f4467d88d213cc000845f082a511c1de804913f6264c31f850d0ad118fe1b18367136d18264d98247133915de27a85768c0301244ca45f986020d9427a85f8844f089c40c44db8e76136426d45f9868600622b4c3410fd1136e1ab83a711ee136c38b8609120215a495b457786861fa22b9c2f7067e006226fc3490bf200b2234c0490ef9028629487e70142485a20ac9e10002117c1de89de874f0d5c47b8718874b13cc2788b52800f09dc1d383a5000d09ee1a282fd0d4a035413b86ed0de60a04089914500620e941d08597106902ee32084d90e7611a405d94b28003000467240bb8ec60ca44a540018002012413d89b5017605c64c589ab29d226da05dc0010a521f9c13d804901762d2c0b8427b817609ec1a1836309bd09ee05d80490002533205dc9a700024edc294804904f61d4c20a89ed0a1a0dc47aa905b0a5e1ae440d8eb513d202ec5a08acb0fae2cea05dc0bb102a27aa05dcd81017602d407c837f00922b3c56691530d422aec7bb8321154e285c2f6919f0d0110564e682d713d909ee02480010a521f9c050921723750006000857304f601244db836702e3262c1a084de800301242b9827b0df614a420a860106fe360405a80bb02e215dc000885b06c6091c870898c8c03012430084f329351806286852f1032091c4388e89131d1056024857304f6091c4d0427b934e15cc023827b06fe3604a6c85290aee278428386fb13da1bdc286903d010e11342448485078e129c4808c351c8a105472f400186ba1bec932826b0002346c89645778df61d5c896912f0b0a18842af85e5199109ee4e689e113da0da413d4573a206028407c8ad089bf0c0489344438fb62762208c3570d561c5a16bc50d208109ee36084f31ea903d620880f484d7253407e41718a0e0d7428e80f11fc6246c07e93bb081a22e2050c3bd014100f60b88041007a03f2050c529027e09ac29480a104f600043a9812fa11e03c6019894e814309ac09780a10cf203c428388d506f2114c160c51d219d03c613580a10cea03c4294875326320c3c09a8a831be615da097c0f104d614a483e8753014219f433a867911aa0f1ca2884c9073902860248eff07920282078c85901ee09ac29480f104f600043a9807320be00cc07e40f184d60b04078851d0a5212d422394e081e314a413582c10ea603dc07886df0a3a012477f80a10cea19e422d840f081a07dc1ae88d50d2604ba160c51d0c82)) (q (ReplayFast.packedGroup 6 0x3b6c04b8103067a08e405c8a9e818f3b1c2618c4e80bf017c06389a109e604145118253131208644e580010102142c5d0852b103220142ff8a1109be039c12d9197136e1ae420a4219820a288c06389a117420004040850b09e614ac1298989103a1e2c40c8eb1102a289417e82cf282653f412489b7026e25bc35380ff21860c2410c4105818e000427981050102142c1a784f30a5214b42ff881b060a3ad43bf8749289e130c4c483031c7104164e582fd13420004040850b069e14b42ff8323103a28943c587670e920b3c897944f020a1ac434e89890de605442cd40c789e6000404080c7174217fc3008a250df6118a300d133142117fe09b86a688c7142c29688191d6204dc4b7825b218626dc053875a859f03f409b80d328aa25ba063c2ad144a0c8c4e58137018d05c64188b38818f25bc353825b0f2e26da02fc137000213cc04082d702e2031c286852d0bfe20644388eb712d6255c4ae846300be204c129862912aa0b3c0c088ef1a0208f47de8fb301f917fe04081370e9244bc34e881910e23adc40e8767069e2574a2789550d7e0c0c37640c78002020428684f30a5a206443881371d6e0ab437d834f09e625ac4ae846306ea017c0f587970eb6155c05e82690b1a031a2f4c6c5223917164ec9061134905c6279850d00020204296881b1d6a0b5c0b88001010213cc16b808109e61434296881910e23adc2e2813712b91716279850d0a5a04dc40d8eb5103221c40f793430f2e25622cdc1c1191d15c646680748ad7000404045699d6e4d0c51942f581d2039c35f8a5085af0dcc60e425d8d7e3e7212dc36f1839015e23285308003000416b85e900ae096c17a830105ae0124000923301be281c12e831906821d4c563425d84ba11bc27887cd10e22ca2297c3650ae1096e12d805713c10bd617a82d689c70d248278b3a85af14a409f825b826e015c4b1825b00ae00042cd8a07233a138c4e8425b80ae258c12d860104b614a4298881928321f6215fc3911de60a4a12dc25b00021dcc16b425b826e096c02b936f0b89096e1a7825b08ba000402b82bf0e9244bc89694210d3a0b8c4b1862f10a6189215fc5530a1a0afc2964393a30a291a16bc057140d096e09b80010ee6015c503805705ae154c4b1825b225a18bc5da42d785ae015c4b1825b225a143446b852e85af143429788191d62012432b80570002086c16b82bf8092000402b83930ad1096e09b804900021dcc02b825b15be0afc53283490a1e0a261758b5684b7143402b8749000214c440c8eb104b613d47218f6705122caa12dc0570e92143429888191d62012432b80010436096c16bc2d71ece15aa12dc81900ae01243a480010512096a2b5cb2b121e15ac563425b94c6096c22f43938726281216bc2d7148d15a640d8eb510322b74516915328620c1455f405780ae00042b485e98ca602fc9e645698bfe1c8c02484f30ad217a44d089dd06820d8417691268bd317a41a0825c8f930d0419f898c8e471c8c2ffc05709e6000426983bd0bfd1c8e02b813713da13cc2b48057026e0b5c4e645e985ae263a2b4c05705eb134c00042cf86121c8a12ec50d06ce1fa210cc0a70bd1058e1859420815335cc2b240578152015c0008529027e147c024880f12d6118c298881b1d6a166479940a980ae000429480a9027e118c287851f009213cc40781630a5902a602b8529027e143c279852f10323ac47b3851f009200044078163015220542cc838513b6094c7b482f5130d02a6000851f101e01244c790b50cee02a20b1c81b1d6a1fac85a805080af015c0b187c91191058e167881b1d6a20644388057009213cc000896b087e255c4b785691e66097412989550612060439180f30432248c07881d902c6057c01e42198302378c10c84bb0bd11f6643892350d72451c3148eb123aa029ca0680df126d0b3e294813f00ae0b3a300c3bd18b50b3e1a7800106ee239c37d88191d62143c7b380490c02288c4ee89a104a626241848181042a049435c86d50fb203cc07d82cf067a13840f88379003a03c40f047d9830220743b387d913960bf437686a5142104960c0916305b2037c09288ba8c033ac443885290c01239e40d8eb5103221c475880490a521d3c311877f00a219dc8ea914708c6029c3148e73088e52323dac1d512c9023604689ea80af1ed42948057027d15a64af843f12ae25bc1b3856880af015c40d8eb50f7213cc4738749225e1a74024895712de0974a608a8512aa256c8a280d512c9239e0248f3280af14a402b813e84f70df47d0405790323ac42878f67103a1d9c000834f04f6117402b85070e921c64a10869d05c6189632286f30b6a1a1a02bc00106ee206c75a881910e23ac402480570efe50c40378f1b045e07cc1ca86850d0e15f43124289872a50c213dc8191d62143c7b3881d0ece1e2c40d87fd0f72195c02482890e92239c4ee89a1150a272c13d8a1091cf1d24283914f11af2064317c5290c5d0a26000881b1d6a206402480570efe50c418283950512189c7cb84791cf11ed621f87b491931ed4298850d08c629ca453c18120f2378a44fc507225a10141d340c7818e03f243fc0030205216e1a08ae284f70bf406a827b01c6043a40fc18d120120362878bc48fd720647588f6713b11f2628787b589e614b23b9c51f101d1aee0f58f2d16fe) (q (ReplayFast.packedGroup 6 0x41448081035a206c3fe80190002020409b8b0b0a562cea144c35d0a0e020416b81ad14a628fc40e87490ece1c6434e849e8357006400081ab05122d745b081ad10363ad49088b56851306ac00c800102b645d45ad41ab803206ac5a18b61026e000400c8b5d0a16299460e83170511110e43b88091d9106ae2218019000202040d682d71032206c4388eb508be04dc5a084e326862b2c0d58af288bf298c87d831708bd110e000801901020b5c2218b0b026e28fa221c0190002020416b8441064604dc5a044418646298a008cf6b0c6a4bb490c83870dfa1a3c34b8ba5067a07dc93d801085ab253408f42c981d2039c52242418c8a2232081c37f06b2040a0c9c38b0ef905d607789e480a3093c510401980a20e2c00c80010c4a064ca2381750efa48cc81f80bf04820b5441b864f01f905d631280190326511c279800100a20204285852d104a1f5440c87bf0dfa4acc0ba84a5134a142c29688250faa20643df8175094a206c3fe82c50a5626b2162c9b31346095c3b68972832701441c580190a52064c16287591e021df2162c19300a20e2c00c8625070e14a426086b909e60004040850b0a5a20743b3878b10363ad447e8fcb06021bc43f485b506c6110491993f901be0b5478a8111251e0c3c162806b1ec1064e028838b003218941c38529098213cc00080810a1614b441287d510321efc37e92b303261d641808175094a19b4164844315dd0b262618e671c720b2436744a5894a093c4ec4193a5660004040850b0a5a206c75a88fd03261102312c05f00a112961b1824b049e43844c2876d138d0da61c3835d0dfa07ac0998ec70f8a09a43539301110a507446a4311860e4d720f7d3e91299064e285852d104a1f5440c87bf06c6064c3f48577063220c44ed419386c6092c37e8577142a1db44c3409d86b602720bac3610f964c6a04ec26325ce1f62008c01120f9022e0058009013a09aa028c08b003213cc000819300a20c44040850b0a5a206440281ef288e26444f4817504a627344bc8263060e4c0c44b877c83df13cc040850b03dd0c466728051826e00640c9808b000214a42b580510e7e130c16781011b660b9607480e712b90b3e39f8a8480a313cc285852d10363ad4799801906964e3c279850b0a5a206c75a88191d62307418b867700a21c8c385877f133e0c141678253130d0b3e1bd82e52841064e04584f30002064c317808083df14b440d8eb50119064e09b80190002020409484f30a1614b440d8eb51032201479980e7271e1c8c81f86b90949022e279800103de0c440458081139a142c2968819100a05d607486c3059d022e00c8001026e13cc0ba80810a1614b440c8eb10caa064c045807d061650920c9c50b0a5a20743b3878b10321efc1a9825b12ba0da43fa80bb0d860bcc378883101a61a742de825f054605644aa41758102142c29688191d620dec09b8743020201d4900808b0326096c4ae817512a90c460f7801909e6000418880810a1614b440c87bf139a26ec8ce895f0c4a0da495989a68c4b0984418431183de0064312856b062204dc27994330fd61952188c1eb069a0dec39f8eb3062249045e847eb89e6142c296881b1d6a1dfc4ad946512d91dfe28584f3183a467418b8ce913b505d6074817483df006437e81ef1d8e07bc00c86fd09e600043bf8081134e096c4af876d12f21ebc12689e88fb3098c1c083070fb105960ac86fd06a649940f6838104c64b9c0b38165123203bc93a888320f91f6681888f70da2062479e47af87022f723bfc1ef06a60064182856b272e0b1c34e8137025213cc285852d10363ad4391896b21d225b2163c3810dfa0d4c131833d03da4b9c1829341058e3cbc81b80651e791c8e28584f3183a096c18b89b519d226ca0f7c01909e6000439181ef0ad618be285852d10361ff431789ba83df1bf43ad8081014e142c296881910363ac475a90c3026e04a40f7475385fa26ea391c4f300021894040850b0a5a206c3fe89bb09e618be29589e28c4b0064279813700020204285852d10363ad409481ef04b61102295c6a52931025e0f8827a80bf0e2c67240198a56017c000809709e6189404089dd0a160bb4296801910320c642cdc7bf1061025e295805f09e6000404b859b06aa18bc040850b0a5a206440d8eb11d6a0a0c4b789a10efe1bec93281f1043209444c4462f812e268412389b68b37000402f852b012e13cc040850b0a5a20644128eb10faa0a0c2cd89b712de2684128898904aa06049fc8a228b370d8c12390e11589025e27983590102142c296881910363ac43fe8283012e25bc50885571312092c12b89b70356288a2abc263060e056414d93b52061025e04084f30a1614b440c8eb10506206c75a862f06fa07ac4b789cb067e166c512855704d2025c511825713121a9e49480b308d1025e30880968b375194385859b144518be04084f30a1614b441287d5139618fc870462586c22772300c7af24c917fe0ac8f2c88870d0c67484428b3717b404b452b80be13cc231c0010102056e35f87aa80bf017c0ad89ec859f3b244f1421984c60c1c98180ef1f7d056e000805f01022d2427982d712be14b440c880513c61afc764937f141104167db945d01b903c6078815b03c5040e0f580970f8a183448b8639266902e678f80dc812f07ac1bf83591daa) (ReplayFast.packedGroup 6 0xd0c17589ac8c6b0a644da9175136e0e2c317c8fd0ef918961758b048c2f13c458144f38cfa263214cc29909e515de00c82650a9e1df2279c4f3139245d44e58387071614a426086b906860c0473889c089e715dc14cc61707161df41328018842f1afc90d41a98116141c1ab86fb0c363b4c90480a3255606a427986a90d5645cc06c868b052a0a643b685272512085c98c934f24e63e8a30bc54f003115de1b186170cfa142c2bb801925a6014230bc38b299a45d48dc88fd0e2517fe3628eb71cae465a2fcca111d6e274a2f7c34310b517a63e988010b5b07544d645a189e22842159c1d5141d087e0ea8b028247045407282b30246088410f9138864b0c946f2459b908e32ba26ec06701fd0a1e0838d6880231cec14283571ed60a1c31d8010835f06bc377432b86561372133c3731d6221c48ea940d014e037c8b6930f04cd15ae18185bd11c9154e07392f68a570c6476844f386ae1e72271c6a90f19107e20f908089b7180c30a8918863b0c045b6426786fa229a01ec35d0a0e44c401e41bf866e099c0df4147828e0e32143c73b063a136a142c4d90e760a1435b86d1050d129638793a8893f0cdc448449787023cf486a85ad0e710bbe28982ef01da1b0c8838319044d118e243849688bf0d9c3bc90fa812b02543e644578b422e6a208c3570029102e199892c874b2a2c22d43938c1a1a22167c1eb06a20b3c5e0818d031616344428eec86db116c20783c112990da61ad86170afe1c7218fc35b0c2e23c2167c1eb06fa247a13fce2319e61064716417586b204ca04ec3530bfd004690c80110db90066063827f013a02ec00c8529114a04fc4f0845f1406095c127897d08ae26aa05dc393013b00645028019013a0004040817513a213d40d6881d104a1f543ed876701761a8459d4175826e031c0008081013a00641678175063e142c8ce8368859f05d45958a4709ea096c1c8878f15d2206c0538eb5271e168c167436982ea291c5318a5d0d860bcc764880b22510c7e266849f1c850b3e59589d905262b1a13fc2cf0002020404e80c7003214a418f89d1137e098413f89e0863f02042f7873f020205d4162c4c31b6509fe1b089210b361f320c8c49f099a46720bac0e901ce291a04ec0c7013a149c1c086fd003200040c8827f06aa098c9328081063e0db423188250faa2784162840b265a3e540f888d50c42162415180db01b205d2162c271054e1bf43be84a505890c7e18f8553000202040d6881b1d6a0064502921113f90c7e0c8801913c109fe0c8809d018e006400082cf082202044f089bf08c6206c41287b90faa0e948708369063e265413f825516a5118e9b781ac88bf265412a8a02888304cc13486a6874b43841b189aa859f00640008081140a0c8c4df4191826e02761678191018e1bf400c800108be141c142809d14a6298412a84e2813b1bf404e83a51d8e110427894d90f062b62220c0e70a1e14b460e881906ca201459d884d1d910e962208eb1103206b4a6c83a5049e2bea04ec09d16790a1639d84d9074e1544142445f859e064406386fd0032000422f846314be294c5318e4314c206b440d8eb50526138e1278a2d1d8e28da231c50f08be0b3c0638019000214a4231922508823ac440c84e288c72d6c2fc8b3c859f064406382cf0032258c22f8019018e0644182856b09c6118c40c8eb1243e0dbc279835504c6194c81f8f1701b6036444644f395fe2bf415f8ab088c70b1c3cb869d08c5138e2a981ac88c7206440d8eb11d6a487c18b836f16f21c2457f445f83221ebc06344418506534c90f419183223392208cbd9018d06460c883938252031a0d5d4fd282603fa0c8c0c70032000422083930822117c0008019018e11042088393035a206475881ab032228fc7c68a5c832306b440c8eb1018e006429492250321104620883938102154c0d6881b1d6a206475886fd0726307412d90c3062e029c502870b064605043ad8ae48883006400082090822110422fc4f51c864edc4628b16888306b440c8eb103560e4c1918283161510465ad8b3d16260a3c5a84393888228fa1b6c73b09b23dac90c863b050f1b2c48c8901082102765ac838104ae0954550809d15b50a1631d877084134e3c06341ab94c60a0c5a041918506096c57940c78032281c0638001010200644e8815b8a1a0db43628289099a486a063c56b018e00640d5846306ba141c37d85290eae44b40ad837f072649942f2889f074e022c1049389050a03f4143819126b90e4e4f08865137d056e1c9845f02b5118e09b856b26de118a063c553003206ac0008529010206b440c881b10e23ad475b84f30eaa031c4ec8b2b09c62c82063c019035a20943ea881910e214ac83080c716822bfc3d5825728ce1ae45528415162d031e00c81ad103221c440d8eb50a56418400085290526138c5658af3018e0064489452b967e45d45af44f3826e154c231856a89c70d9ca4f865d1951118e16b801912c506ae23189030355127e1b586c31eb1118e00081ab08c6020409b94d9118221dc4048a9488c706ac00088ab08bf4e844824393a742294a144ceb701d217a20d5c1ab0032281a0d5c1ab08c614341ae801900020a2404081ad103221c44028393026e1afc9a18b3b1d924dfc5794393835a206443882d714a60e4c3a483052686508451b42898032)))) (q (q (ReplayFast.packedGroup 6 0x23b430a81bf072a4ea20c7c5290e9e1334138800706ee0d2c35586a9031e098c1829403112a138413580fb1759063e1ca85290e9e1aa43558271000e0ddc8bd85c5043225147a7823d031e05222e2c5290e9e1aac138800706ee45ec38793d7066e2254a0745ad83d619ea2c8cbc326c515c645b935e821b043431744d582be4cc2211c52909863a4a19dc4a513dd08669e7833703e2225421140ef803203bc13892f1000d04c68bd933681df09c400380bf04e2001c077813124b60862098c01909aa0cec24e8529098609c400392330262313c282840709da03349d7442b8b8e17342b240ef885609c4003923304e2001c26a8f0109aa0cec24e8271000e14a426180c7026e45eca01904b01de330c1898e39037a1be226ac4d5003115a62b4865d0cc239ea2b4ce850cce39f22a6c26b25de225226ac271000e14a409b94050ead133637e86fb0e9d12e60c285c703c1128e37d8f2888eb2b9c30a8564885709c405f800682c70d2c0b1440983e241ea19dc271000e020400080b387060c848bd80b3280617ea12ecd89190501d612e8a68800f001c32a80f5002201d2163cb65268a2cb2149c6fd0a4640e212eca67052628ba03ac50b00ea0dbc073921f04b61e4c26681ad901212820c8c1910d3d064e3618dbc80eb006403a910104fa06b440c881b10e21ff40c981f50a164d0c53582eb08c60d2406992ab146107d612e8a7483274e3c03a415b835a206c3fe8819100a127429484c30032142c0808db301d2292417584630692034c95584a280eb127429484c30a16064c0ad830503ea1c0c27a874f035a38e440c881b060621c475a934308ea289c03a8a3083eb064c00c896509e216b40fa861b1da64aac051854c83eb164440c8871268621620adc1f514d6056c52441f58a161644243881910e220142b4842b14a1064e00c834b0a16102438184f5035a206c3fe8eb508ea12e4182833b04c60dec1a5849d2556028c16392e703ea4b5c34781928677098c3818a2f08c61414069833b036d12e600c850b09ea06b440c880510363ad423a84a3103a1e2c3fe92ab01a612e43fa8a48897313d423144a3945e128c515447585260d2426a4409803212544b6433b823e4b2c2af8084800f001c040400f8c161a22003c33b0caa03d4008800f000d057620384750a3a480c1e380eb91fe4812007c001220203d41b7850f271e14742038a1320ee14b406f8819077a259c00285d5206e141425c4007801e284c003800f00021414024836f0a1e14b483b881901be0ef4438800502ba19b42b885d503ce0d2407585c4801f012400784f1141a09244cb400f80021bec282800700920dbc28790770a5a037c40c866d10e217547ce86c10b89001e02480010812147c00780490a1e001c27a852d10363ad42b882930f6e1a845064571a33a263a003ca1306de001c83b433b8caa03d40088571002203d40009101271e012413e834b0c2e28c48c28f9d0f5a0cec515461780224e3c00086170c4b0d244b2843f05d5185e880896c86771ae4314837504c60cec97189c3267516b6538861914e915c60248957049225aa26ac2eb14cd127e041801c84fb13d42788a68843f0d4c0ac80d310bd0826880820881eb03d44d1414d99524b948d240f58022195400c80f5029a4b4c10f83911032143c13e837504c60c146f2938f15720d24312427d843e13d48ce850f155a0d241758aea843f4404287827d15de0dd41318305271e2c1c6f28819043d09f6886938f160d053607a8209220228ec0a692d3145105361a4938f147a14341758a3881eb006407a814d0cfa4aac285827d01a614b440c881b103a3ac443888050ffa3ad43c5849f24be43ac26a827d01ce3074a2a83170ae21a7437282c7232e2c122b8cecb0e122c0a26acaef08c62baa24fca3b08c628e20a6c959093e26dc886814d06ea098c1828de510320e444da419181ce064224fc9590a1e09f48ce852d029a206475884090102487c18b89b505d62c0428782bf05d62aca204c34b06f6098c20483050a0a45ec3f186d3176603ec26a86470c9a16ac1de848900e61594a76925c84fb13d430b414d95de2ab415f8aec81eb03d495580a30ae2053207ac9590a1e16b44ac84950df62064758827d01ea13c45828aeb060a127c24d40f59032256424a89b727420dcc0408eb104fa140c37d907701be03d4336c34b06ea098c81b8409097103d68bd85030df62bc46548629080e14741e383c92776244447b801d0c0603d22b8c30b014615c232ac01119c906a61a6944e802304dc0d48011134d193e2ad942884df1a6413741a98352004431fc1371375043645f810d0216352231ac1db11c652d2317cc85194a042463f44a3890e10ae07486c3094506a609b842b0c5e012447e85290032149c1c386fd080e06a428292ab098213b406c8d1c8b634e9c4f145778d862772215c011026e15dc21544eb85e64e0a215c137085600642d884eb064227ac1b884f522f632a4314891b273513ae27580808b630dc44f589e909ea1f02275cb4504b910ae09b89ec881313ac2044299870e36045d985b10da603e450b83070855064e584856480230a644d182990c6a18fc1c58529002200640d482990c6a18fc00881928c7f18fc00c83410a9e262a31fc9b70a1a18fc3f4863b89e226b231ac299136a18d402480810a16) (ReplayFast.packedGroup 6 0x8ac4e391150c5a21e497b880101ce02041de8057137908ae12d8019098208ac509861914422754506422b8cfa02042a9899d068a079c27984070a061bec37b836f0a1e045450681d5178a1eb48d284151032276411589e9077a0f1c1ba89f7013e37040978b9b064a13ac18490888aa7143c88a8879100218642788081077a015c4f844c18982096a114c2290649130626082d709e713c450644c18c5a154a12dc0190176272c12d834d944a2754508425b84b6020428e84070176140c50886fb0a1e075440d87fd09da1214444425b86de02ec2d08c1c817702ec12d834d002112563f989c888eb194c1c2930487232724968898c869b501400c42bf93aa265a159c9eb13aa278a05dc01904b60acc05d94470a9e0afa166ca0d04aa265a15fd4050ef90ace15980bb0a5217c435c82bf070e130215fc2b30be21ae415a89d5017614a415f8a54856709c400c82fd059a096c28280bb0a521f9c1de830f22e2132415942cd869a020215fc47506be1302159c7591c71096e67280bb8176096c959825b059a02ee05d825b28220acc9c7806f138e256c4c682bf13910ace15980bb84b6501405d42b384b6504415942cd859a02ea1a6c4b9141d0b360f5834d06f61bf42d1903f0ca6415c4588b99059a221a12dc25b092a006212dc137056603d4003938f1392256c4e3825b057e13ca159c2b3017614148a9886910da1ffc4008391052612144448964856702ec282896d0a1e0a4c24282b310361ff44448a0e84b7256c4e484f504b50c8e191896c8a9b191492745238d6237ac08f405980b203fa275ce091bf60f5464a400f8b96003a266ca690973142c0ea84f10d4a4154a4c44a58b9e50e223ad0e11d82454a231c2fd0c1d11061ac844088ab13e423142898a220a22211c51122ad058e1a88162800f09c4003426f819e09ba10cc21917a510561b190a8874f066c5db439b86a6233a1a5c7150e610cee37f8880863749846ed42eb82a20bec6e940ed92da289407689da858b0f540dd8834858306d40d98cb0853f0264450423f9aca09e473142398b0a0b02118c1490bd507c636086f081db03b42ff41ef928a248c11f41bf8a0e44b42fe83a68323098c7df41638e925082077c5270736486203ec25504a625e2037c0ef0a5204fc0378271000e006403e839500fa058c2d6406f80de00620adc5290635052e1be818b142d02be0c68a1680df06fc0c880af04e2001c0ad806f060a13d4287852d04c6206c75a85050696052c0408c1d062e1c2c38485ed0d3a0a7c14e81172615052e18284f50a1e14b440c94310af2206c75a81ef15c20bac18b814b234907be2bc8349209e2842037c19102b602bc138800701de01bc27a919d0a1e14a40f88b2f0fae2b22037c4f50a1e14b440c88711d620ddc16b806f1e35056e0ad80ef12ad056e0ad80af0af20644077862482b706440578271000e03bc0f7896f09ea1d0c3b9815b010107be0c884f501de14342968819103621c475a8e8914924e9c5154191815e07bc0c8850f220209c400382b3060a15e48808819286228920c8c271000e03bc294819103e31d0c3b980810202039c1624191a20209c400381f109e206420f8cb2d221a2d920c8c50f22020ddc296919d10322ce475888711e360644037d1d500de0204053822f25c507be057910101de25b20dfc52901de04fa057c0af0031063e225823c815f09c4003818f1e02063c0778271000e14a409f839506963acc8bd81ef015e0e14131865b036e060420a831103e229e478b40af8a5203bc282818f027e0e54759834b04e2001c0df8523080e40fc14980af2506032478b41bf8a0a063c13880070a3e06fa0f7c52901de45ec09f834b072a063c13880070462098c0db93e303e2232c0f742318a0a063c13880070a4606fe20386532545063e0778529027e06fc54285290e9e063c04084cd037e0c1413180ef08aa130c138800706ee0d2c8bd849b03e208e40c0841506221ae406f833b014e4f1c1188f2f0e1e421c2b484230c5613ac3c7442394ce3b2477a81d4867709c4003818106ee0c4420a849b03e20c1411e8d1f00ce3cba135c9652742284211cd17b0a061294a0a88950d56503a0dfc18f0a52130c07781010db606fc6d9842305ea02020dfc52901de45ec1ca874f099a09c40038377047209ac0778529031e020411c917b072a1d3c2668271000e0ddc1a5833b016e02f40988f2f03e61c3c47b81bf077e01ca0dfc69d014e12e4681845d0a62206440e8eb10ece430c0df433ba2f609c40039403047a194432588f71e5e01741e08ad4847314a43a7850304e2001c1bb834b072a45ec19d902704710cee05b80bd0a9908e611e82390ca2192c19b833a88e31afc54b426b8306061423a940302623cbc0f988f6831f09c4003834b031e14148bd8407016e02f4135894d25de1bec37f870100060014151847127e64e44356447586ee0d2c7a38237030a4a442d4847489d713c45b1426b8a3a101c5b4418f831e09c40038163150a409c1388007031e058c29483bd099201e42ec8b8d1d0626142dd897a843321cc7c5418f84e2001c0c7940322f60c2c10c8f2f030608f402e83bd15a90866294874f04e2001c35586a904323d3c11e818502910866294874f0d5609c400386a9128906fe4ae84eb12dd063e294874f04e2001c1bb834b031e)) (q (ReplayFast.packedGroup 6 0x108a282c51506e64aa4093450385ee03545b64191860e064227ac6271af913ce6e0848e89e3197c37544eb89fa420212ec25d1b25137e07380e914991336886897686770ce4001829a810b0d3c28387491df617f426680fd010a0cea266c34f0a0e1d2477d85fd0df60e3c45c88c306770e3c1a785070e921c6477d858506761aca174c42b069a0ba4037813706e220fc42580810b320ad2174c42b069a0ba41bb44c1899643f225cc7ed0e091256180800688db0e1c39344698dd22e54331866b1d29119e6e281a7191902be1be86d5015d000600086e688cb000452541e58002079221fc001166d10ae00089d6882b00044d843f78002286a1d4c00114010e46000846c8707000459a43778002282a1b8c00112d10d3600089c4864700044cd42d78002260a163c00108cd0afe0008b66856b000450f42b3800227d20d9c1b503662e0213ec46908b251ba132c75d00861dea12dc6ff0e02159211cc24d049627a2115c5832369085e19490a28403210c0ff820119c5085672994d11d150826459869d104238dc74041ef8b3607bc72e83d31c9507be1eb929683ab00044f3899b048e26c20aec15d15521a8c548415d8d421a94549415b8cf22e7a017c001138a28740178a0a829b00044e294c31439014602889b4824b03ac32280bd11de4fda076c51909d9031e35f8373227502fe1b390fa81772c5c58c83a1161d01d67c1845480df000450e405f8a2242fa01ec6bf0aed00b63a38bc6800f279c000c0bb018e001c00092f1007a001c0008383005a01bc05d89cb138e27041b384f1195218a405f82551e0a263201ec001005a01bc31f4001807a00b4037852912b604fc03780bb005a272c1b98209092a000201ec03d09ea1c0c016806f0176031c21f89cb12b6271c1b982d7195219f404091a50c520e44203924c8093101c805403d807a00b403780bb018e256c4e089c906e613c460e814c807b00b403780bb139500b605d80c7007a001c016838b03dd00f601e802d067e0bdc05d80c70a0a001c02f850d28ce4fc43e787d30c523ad440081d5024a012407680750a42101c91980bf077a116c0028f2881db00b4092806f0176031c003852901da5282092c05f0a1a00b4a3387d3100207543e68871007a02ec0638007010214c409280bb0bf1049622e8a0d12ca11944f88407246602fc0e1889c80bf02ec1a6805f007a049400380bb018e01bc0764125817625ba076c4d302b9017e0ad8080807b00b4090805e805b00f41158007005a02ec0638011024a00b404080ed041204dc26640ed807a00b400380bb018e4e8404080118c8a0042016c125007a02ec063800701da27541a38a0d005a17b42fa8563057d03b6092813701d9053611c808081db049401e80ed000e05342788a0d12ca265c8868216829b02ec0638505080e08540028125007a0534040851d09da1214076850d000e4614296881b0ffa22245068965132e085e4e9915d04a625fa10ac03d01ea053625c93a112c903b605d80c7000e19f4272814d01da0b1c19141efa5e233920aec52107060d7437d8505080e0ef491983c7277613b404f80f712221a4c04c848925e616142704125824a00f40f7850d000e27344f1815d03a907be092895f139a20344f1412583de001c0928ce483eb4e844af41ef8972278a01ec03d03de04dc4ea80bb056a29aa0f7c03d13aa02ec5a3418d86124fb20aec81d0f164dfc44d403d807a02ec4f68209144900f601e80bb144611944fd815b01eb0ef4040403d807a02ec4f689dd026e25bc4068a10807b02ec4f684df02b601bc05d89ed144a288c33e8081134200f428780bb018e001c29888191d6203d4129898882b702ec25c8a10829b0df41ac81eb0f8a4aac051820f16fe000c0208f1f03dd0496269808081eb44041bb8505061206040ec81db024a08541bc86d51dbe052421583f707fa08ec2f0853281d70d64235864503d60df43e28ee1031a21fc48b821080334d144e64001800e191404080010023147497180bd01d5001e003813701ea143400c8011134e17a4a3340f5803202ec4db40eb8a0a101c4e193bb078e13b404c848901d50066003813701ea02ec063801906e21434003801104ca0acc509857281eb001c09b801906e21434003801101ea13c42b9861913d103d65068057849e278a00cc007002200644ea80bb1421006600c8137000d006600c80bb018e001c0088a2513da02041b190e1077a1f4c13289fb1002015c5114019800e004428580bb13da28441b184f10ae5001e0a6800701ea056c51d89d51471001e003837103ea0064282821702ba0202115c4f50a1a0ea20aec4f502ba08aa10bc00706e207d427a821683eb08ac0a68007003214141b881f501023394880827d02bb32a4314815c83eb08ac0a6801901763394880827d03e9001e0a680bb000e290c0ad8a7513aa29aa0aec4070a3a270ca4e815c829b056c115801904b60dcc20a808106e6284c0a644159426307212dc0bb1422289400389d51395056e00c815b045702ec21f822b12d625644b7911510f220043da422b80de08aa11cc5030df6101c28e83bd078e0f2427693bb013e244404c823925e508ae00c822b0c76096c04089ad0a3a101c07a850f13aa03540ea89b510361bec28187fd078e13b4488848522cd096e31d80bb05ae26da115c50f04b6) (q (ReplayFast.packedGroup 6 0x1ffc3b384f9068e1a9415382fd01aa39c413b824308c6501c140868d0b6e16e40a780310d8e06344278f2311b500be1a683770d4a04dc1b8849d090e130c17e80d501ce00bc28380c7056a1cfc2b08d751b66231c7f340c78a26031a16ac35505a90b3e20384730a32194c81f845b017a48ba159c2cf1d5d049e159813d13be049c1858ee8866f1cf4896832f0b0a24741c084ff0a361884202900106961cc425493f4824f0acc09389fb022204e44b0833713f2224c5ec89f1010204ac4e74337861626a41b184ce86170acc19b875f01660c2a19bc12713f50c2e09389fb061625841c282b3123a1d7c37e8365066e27e41a1838321c24c6c4de8ec7139d0e0e1598385123a27e43e78eb5242227c219bcec315a5049e09384d313f1049e09389f7056613fc3a3882b0616049c4b089f1098a038c1e381bf13790c2e09c82b2824f095c4bd82b3024e04e44b04127a21a273c77494730a2a0d9c1be862b03020c2c1c187cd1d6221c48848127246a0cdc992430b85f20c2a269c367099f0c0476789f08997133c26580d50c3e090a1fbc6ed10a6431442e4383a332519c1a08abc8617095455e42fb8a2e1dd216cc95512fe25d428189788197422416e82d900ce032c07f42ed85e61a8428586ec85d714441fb403b86ce00ea15fd38f02210ae60fc834d05ae0bec43582ea836b0a040da8462848b4d0c21f418d882a16d42de818d05ad058e088812184920c8a023c323048a0b5a000c1110242058c0378371000e10ac17680470d3a511c215836105da0004a2382b5227606be288843e808f511c28380070856011c000832303aa0d0498d929d0f99058e090813706e10486088812120c60afc0b1838306e6145438f842b082a03947b387930f2a1f0c43c80010e55058e1c185150e3e058c171912f0d3a0ba418582d7085600040728f670a0a1e4c3e18767035e0ae21c1d38f05690afe1c1938f057d048609084d3027d13be88682b489a704443a18749057e0e0e88683828993197428741b18aaa1b5a0d3c64f2055067645681a7115100860d8819d004103b627e840701d911b6045813e887f022c040440b8b4a45aa1d4c59d20a10c866c18dcb0216322a162ce39117a35d215bc359291509861e388fe811704dc003826100de022c1a6828f06ed098609b800706420ad41b3808b069a0bdc16280df01f210ac0008261056e1f0c3e890e0858b0ea409b800706420ad41b3808b069a0cfc17b837728ce035435284810f9e1f445c487b90f161d9c0138281021e118c879857b009a165c16243a9a466105409b8333849e001a190c137000e511c088837701160d3417b80d50d4a0c8406f80f9021e10ac3c487b910710c8691980b5849e1052045c137011602d4003811101fb0954191408b816a022ca23846d271e1ae4003849500de533c07b40b5811602d4a23846d271e1ae4003849500de0d0c07bce7106ed02d604592b3026e001c04a8414811704dc04540b384aa0442045c08b000e02cc1d484d308560bb421f923301ee02d407e8953064600ec0378377010e0ef4159800109920e8425d8e5080770d0401d838c81fb0ea41aa811f01fa13bc0378343071a1f3c75a870b225617b476a8322816b045c77e894c812b093c088408b81160c8406d891b03aa045c48483331d9a092a045c08b1b02237405a8aa70495022e1aa8495000e105415a842b0116097c04a806f03aa092c1278725022102563ed83430129022e1bb8001000e1254a64806f01fa14b41898321082a001c0ea824f0116254c08889310c22102a296c29b03aa0564125c007082a092c16b452b860e1522294cdb7198e041c6bc45219bb63804a548c9285470a8c131831289a30ca497e44c187920f042624471819a03fa213c6c308e1108e7108e29083233c2208cdc127f9103621190fa86a70d4c2ab43f786021afc113c36710f50446088896b02720fda10fc48b01b904462b181110a65048e1be858a82230d74088852113d20bdc1b2833f07ee283406a80e31446249458a852d13662764213826109a2048a071c0d50d4a0bdc1b2833f0a2a519c66084270f9e1f442408b890d7a038c3dc8767004e0a04231857b058904462b182270222288c4e3910d13b20c1c1fb89c70222288c88689d9043e037c208869d04c64e8404083010a020dcc28a9303077a27dc002913b0d720b740c38189141a3af40398ecf144223dc5cd840d1b8238e42a281ee8823271c0888a23221a27641318227060e18ac8188608844f0e2c9838985138e14ac510811114461bec88689d91d8e14c2088c5530d3a271c1fb8501027a0d544f483010a5a089c510873d0822249489686a9162a0cc44d98a0d13b204ac29480810f261e2c0878111048e034c035899d023e0834442829b0ec64c9c18942278686250411384c10f9d14b6180836507ee03944ec8b150a59154e2a985638a4227a22a9c3f7138e0aec299c52b14410aee27f82ba8a63092c4d9421f8a62288ca068eb10f9a1454180822712820d04510899d0df63b1c4d9824b0876087c4c2453187ee0e042088a210a4227a4295c365060214aa294c52113d2497c040836b07ee0bb4294852d944214ae7678a0c8a53140428d873d225e2dcc49e834b09661cc2290c13d07ed143e3348e748a1b534456144438a22110c890450b9ce214ac42944239cae) (ReplayFast.packedGroup 6 0x27b442589cc8233046408a827f137d04664b78a11139627742658bc4821f041411e810f0e2604540bd89a2822b2a8ca33410f82f6269a082c3010ea5040e18089e081fb09fca4d40fb8cde115a07cc2ff1d8e2a3207bc8d104b903ce0f78401024d03c6230812681df150ca5340e18212042c63e40db88364baa063c8f5024d02d6080810c811713fc0004085807a0202037c60b11fe096ca4e406d931225fc4c3845f12f1011e0368126805f108c675841719d9001e1d081268003021424a800701160ad41b3837700023b3c0374001816a0214003808b056a0d9c24a80010d3a03c421f4001816a000401783550df64994283837f01160ad40238085092a001c131890d220a44bc19185e50eae0d0411382eb0d7202046c080f90aba49ec40f82e081170004017808b060e0b5c0428007016a031c14280d984ae0442063c377010a1254003806f29921ae4077824a8117021409f802f06aa000413180c710be02140b2832301b24f8c0458fbf03a903660428007005e057c12882d6811700bc00083550dfa021404540c7805e00041aa81b70dfa021406d80d9016a031c9c4808a818f0e0449840b5810a04fa045c60103a9021609b8371005e0004042808101160ad405a806f018e04440708415031a18ac191825305ad038601780c70222000405a806f060a0dd41aa8249049a0e5c19182d7119a045c1cd40c7800200bc05a876100dd02d6042808101160ad409b8371005e0004182837504c6379443180c706ee02d4381802f00020c141ba826306aa4e9c19192e7268207b44c090d50daa1b3478b8565022e1da205ac703005e0004182826306aa126c5e0800306760a7408b86ad259e02d41bb40c78e061d3c542408b805e0004182826306aa06dc7b480e10da62ecc28f87e31196044424b80fb01e610549818fa30241021609b837127420ad4042812900dd021609b837127420ad41bb86fd005e0004182837504c60d5438184f9010a1fec431845501a6444c78b92d71e7a40dc04580b5a74e0c8a045cec70aae4b32042c0e70a263ac440282e71d92213420a404d82da339a000c377000201bc026800708560d8424a8ece809b02141ca8377026e0dc421580e506d60134000806f05da1ae4045903f0829022e042813706e210ac072836b000201bc17686b9009a1b0c040915b0d4213e41798743022200bc10d808b049a0b5c77f815903b607642da873321160ff41ff84b90cd23892045c085009a1d0c0b14085810a1ae4215813706e20dac000806f01ca0bb41bb4085809a0dec09b842b0e6a147c04084650202064a026c2b5009a04dc1b8910d0855013615a800100de001c1a18047085614bc1b8804d0f9a21c475b843e809b000403780070fb610aa000c42b0002013400382b5010a1b14074844306ed021621f813e808f1454023404d8856000409b84ef06e100062158001026e16641b8837702560202000c703000210ac02680b520c60dc400383610df6022c04087f50f0e1efc0428830816b418c1b8843f005e10ac3818001000e141c24a906306e20134069837706aa047c1c38361093a03a436184c307ee1a74248910519a239446ce81df025a3c1407e4085805e097c99680fc809b1c0c0008333082900be0178007069a031c1bb80f7009a0444147806f00022a7408182b5082a519c7558244809b00bc003834d05ee0cfc02682b506ce0e3407b804d056a06bc017800706ce031c3e687cf10e23ad43948085029a18a420a808b028901361a6802f000e0ddc06a80c703f20bdc19f80b50f9e1f443dc87fd0f161d9c352827708c6095c0898281021e16ec026879a816b00bc00380b5005e03dc0638007069a0bdc19f942b04ae10ac22082d681e3144435f913a818f00bc003834d067e0bdc082808118d20dc407882b506ce031c1c687d10f160ddc06a8a86820b00bc23640f7805e04fa078c02f027e031c191802f000e0d3417b833f0a4e0954088927d0c8601bc35c80f6818f00bc0ea4085a22a4524023c1af06e100be1a6813705d20dc41ba811501e210541b780c7056a041437b8323068a079c017804706120c9408c404781e210540828046805f041419180f1005e0444174834f0e9244bca27869d010a0ae2082c02f02220ab40a6834d005e0444156806f068e1bd406382b5026e0dc4078841506de0454174837510c63ac44389147020a0b5c184822923a904160178111069a0bf4156806f0d4621a43b387bb068e0ddc06a81b481e300bc08880f10e921d0c15a82e9026e0dc408294310233218c0a64105872a03c6174802f02220dd409b8371069e0d340639421056a4e8404080f100de1a8c0a78323020a046427a8376829f1aec757913d174504161a680f100de1a8c174834f289e0b5c0fc81510a46189c6f840f1805e0444174834f289e0b5c1a6850715ea44bc0b583230d3a05441bb80d5228a353c3dc948f10aa323c0e08462818f0afc017c34d06ee195c17480c705fa00bc037874f068e5304a0382d6805f0d3417483770d4a031c15a80d5026e0dc41b982fd0a2a44ec35c814f064600bc0408375069e141c0c6914910ee1d9c23188030b6a16ec16b8127061203c4082811f11ba0f142c6418d86ea04dc1b882b30829053e09b8371055e0b5c124915d0829031e017808106ee0ba41a6871f0b3201bc0a688690f76))))) (q (q (q (ReplayFast.packedGroup 6 0x379c0e68e0d009e07fc011825188963a32111c04f089a172c11181131a75088e2e685cb009e094411181cd1fae11342c18567022615042638d211a4e344425681ff0562350a128c44d0afa044c69f422382da013c22681cd03ae160c2be819b18e631c463a86650f322104225809118ed05b602785810afa172c0898e590b9616040278113022219744934113872a15141bc8758812319742ee82230b3a18c2027c04f0226040c0eb85811fae02446538d5b020e366a048c04f0226040c2be85cd0aa205b40488237850e0942048c103039a013c7eb816d0226160c0eb858104a6376c2bf85cd0ace066c35a81ff0f421f7c04883ad098a12b411b8491055908de6a98d45056235aa0b6c04f0226160c08181d71bb615f42bf8cb3196a31ec0ff827909221564048c0910001013e2c1810303ae16041298ddb039a15f42e68555033632bc6ff8e5f0d6a1e64413804f1cc2116469681770bbe0a9c2cf8e651f52092a089c5cd202217340028112824f12ac29a41138b06040c0eb858104a6376c0e682e30afa17342b3819b046e055433981131c06381432e88d882273f5c0898da5190210c412f411381a616d40b6812709ae044a0b6c16d1a5e39bc2ce9029022e33ea0b6c05503fe2364a6d82b1099239dc2568fa482ab205c262413d91da120a07ec5cb0b9a104c2418091039a1734003844b089a150411e87f1135902462e6800702da104c08185830afa15fc2e585670336376c1bc813d01fa00143d38f2323d605540fc831b04e20244a0985011e7e0c3c15082a3039a3f5c7a488171b825114339840308422c0a07ec19b0b9a172c08181d7039a03f2156c1071b510a8e7cb8e628543001428c8459151640f49e48237096a0bec3a88f530ba61df45c38bb881fb140400280070afa0444150806301fa283c2f98e5e854304442808005000e15f42a88555141e17cc7018cb31a5e013c41181771cde397c2cf82a7102e1b741fa429d8e7a406214bc5cb02210a1625a90d48207172c081811083a3064c66585431975040e0e885cd0b0215f42da8297040e03c4000845d050a27f4350921110d21d9c08186f2852f000422e829683a31734078845d0b0215f42bf829d000207442758a04853b00042e680f108ba16042be8285052e281427f836904aa265214bc5810afa13aa142c4eb13c10a060038e4884ef0a8c18a427384ee09cc0c9818d194109de70d8c9d035e389a139cc9b02d6387a133cca51c46064c716425f9b4e064c6cf425d9c9a06bc73d425983263932129cddb1a6e00c465340db860e0a82017c42301b600ba128ce5f16aa3692126ce8302d6399a125ce531cce064c66142498a020002122c0d30a550676217819c84871cf423984fd246e136c20f87e08143145c75880a123a908e608b80e0846f1e8c5454235887219e4079422f93a6284444c89c0845b04e4000422b80ba407a0dacf71210606d2114c33f125d086ea6b888a840f04f4000413b827600020f7d0a11a1e47643de407580ea413a0bec51301ce2014250401586ba00040be8081090e005458a8387139a241c4af417d83de000439e8893225a24742c2838516e605f434788850ef905f639e84ff0a36426c0be84511edd07be1978000828b1a7435286a1137605144f541ed92f208e44d341e7879e17020efc3cf072107561e783aa836b0f3c163412787ba049a0d7c3d5024d064e1e98126831b0f44093416d8746049a0b5c3d7024d05a62df812682cb16ec093416398be14320afc3670819054602983a8829f169c115414d811627ba0a3c4b70c91051615d8000827f0dcc0a341378a2a099a098c25b12a1048612d92ac81131d0484d408383fe15d411082590f661ec441d882707d1011604180450b1e000404492210775022600085190b1e01147d6904507c20f7c2a3808902d207142d982730242159409893770e5a11447b782088263163c0908861000214640228fad208a0f840418169038a09cc228852512920822090c0010a32163c0228fad208a0f840b481c51efe157c2f383270192033407040898106000c022858f01120eec03484390812000400e851923f212340b092208113163c02283bb008a41141398083011208d41178069000649a4a0181311f9102261ef80888107020c2c78045000608dc090822d10c2435c2d98565124604a624680ed81da0002090c0830466218400180450b1e16cc21a903d12461234067812109c20d547e44083a08a0ef400180450b1e09cc0b49045038a21840418129207a0f847bf8069026e005c68e848f0d22082209bc01d01920382094c3df086a1164044408390c2000c022904507be09cc0418459023e10d4044c68308d20442041c0451dfe04a41658fb110c2000c82283df07c205a40e2806904e6007404488e101063f2414b82088107020c103812da0ba03de27e800081c3038407b412984660b4477f4121891a116445740e181c2097208fc0cd2079046629d87a2821f116434340fd8b4a03ee3d183cc81ab13fc2a188d30a821bec09e8139225a44bc34e808707d6169409784c501f617447f08611112606fc07e81170f460fac09385b5020a043c08c89bb13c2278c1d080d51ac5046608c8247131a04544d04119936e04544d1410f9fae08f48f3810c81fb0fac26285b50f46041408791e701fa45b408c895f1376) (ReplayFast.packedGroup 6 0x2041178964833f000428c8501125224542a381eb02ee191475c418f870a510a092c00102f20094103835903d6140403c93c108ea113c0928750804b00940bc816e82f7201c000416f82de0ef4097416f8002081c187813506b2249409c808101df040406ac6db007900962728087000203540bc8207061e04d41ac8925027207e4280817b0b2615442d285af07860784040810101de03840b78e2f03460c84213856f1b2e328c6fb80e9004905ee00080d502f2081c1878359124a439c09c850102f6063c1cc892908d6113c1e083bd003a040436d82391daa22143878e0a807b00f41728d96831f00040bd876b01a905ee06a8179040e0c3c1f581e10002081c06a84bf010205e41f5830f02724b0416c40d5800205e4103830f026a1394873808701aa2e6c139844d031d03560008087061e04d41ac85a502f609cc2a280d482f700042a180012306442a081c103012905e61be81eb02ef47a411d41739de207520b6cf19000105a60f590f91da9008e2ec80230ba1006e41e81bd003505466fa9435258105362e583928297429c53e80f280df101c28e806e82833cfc0048f62827b24a40c1801c824713fc3a38546822b47741498473080e3c643bd885721fe0b3c772821b02e5040e078811080fb013c03e811081ab330c38d81af1d0502be67c8095812a081c4f04095820626fc000822d12c60c0404a8a07221a274408a8a050df602bc3e69199068226548738ec701aa0442057c103137e0c0404a8a07022a281437d822d12c644344e882632742020428a83551d6221c4a0691d52242451c06f80a70d7218a4271813d012e09ec0a581f3015e048c4a688f72612053209ec095140e08b44b18103137e00041808115140a4e8404089ab049e0f1c0888747037d0456116896306ca045204ac103137e00041808355045a258c1b2809513a22c5408a8a04820727f410389e105f208b44b183650d4a3b3c2818a05010204f450383bd020504f6000873d012a3da44e84095812a28141b0838b054e0a2c08acecf13f90256000891d070a26ac0008247132a439c04a4113870e1d2c00040d5849e26aa027c04f040e264405f8081000203544d0873d299e267c1808997209e21bc3ea819f051e46644c7898d0532255a06ac20713220d9c180811301aa267a089c04f045a255c886898f040e264400087470222265c2a18545022604f44c6411386ce0c043528481045204541cf806b0b6a03ca06acecf132d013e4cb82071322013c4cf94cf017e0204827886f0faa0c0473886b901aa11bc4d040d580023da43b7898f06be06e2027c207132200041ae80bf0102044c02789a1112624943be404f800213fc05d8997060244bc1ae800109fe145c8be804f0272151c4ab910d131e04f40888bc7132a03540038e551c4605a41838970827b095c12789710c56262a027d12f225a0d74000813d086645dc14a804e827b265c89685ed0002265400385410429044e4cb912f225a1614103800109fe264405f80810a2e2634359842d09123dbc089842508f61882089d12f0d3a000427f85170272151c4ab84bf020626844498293066d040e180811502ca038a05fc0bf040e264205fc0bf133e08b45408956817f040c4c6800106ae044c4c78b15134202fc43c8795045a0a0c4ab411385de08b44ab4103867e000409c92c512ad01ee26c807a817712fc227409181b207b2011c57d0046040c05d80318002150474540238122040c2e580bb0afe160c0118031000211cc2be800123562ccc89b85410282266471c4091820602ec2bf80010a823a42018c1130b9a001408180bb0b0616042be857f0336024472c8ea31bda00c486c8799104e04f42268d3e827b066c22584471d3e054470a8f25027a3a2a048c1030b9602ec089857d0afe17342c085830046113422580911e4a111c225800502221974746813d8a6e1252048c19b047a05ec0b680911b92386470b827503fe197455a87dd138d024604881770b3a054409e817920760aac6a141779d4e350437281771d520aa481d8dba81231e9c3d48f23108a19940488dee82db37f46958e5b012221240a8413d8b3a05448608d108227172c08180bb004615f471f844b1c82197408841038176008c0818e2d0b06008c08180bb0afe484c2c08e490afa39cc2e5813d09d640646ed811302da05043198cfc8227172c2bf857d0b06040c01180bb027a1604275811320322ccc89b8e732426050209ec583020602ec011857f0b9638b424a8b3303c902ee00085430002151405d411385160414131934a817702ec000857f0afa040c2c085cb022613ac14e86771cbd044e2bf857d0206008c05d80010e8a0a743998f97020a38aa05dc0010176040c2be85450a86397a05dc5cd1fe200042a285830206376c089857f0b9a160414b80010afa13ac1bc85cb0046398c13a8e450ea2001409e86e51cca176c05d8b31093504f62fa85f30d421562089c023020615f42bf85cb0b9a044c3a7875706a204f471241138046040c089416d883a080c4ca41138a8a389207ec32920fd013e2a08e388047008c111804f039a15f422580fd044a088470840fd809e11340e6844b047a05b407e8001244226aa011c023009e17348774023809e172c0898023044605b402781cd03ae160c0cd8c99191e19943cc882702a2112c66640238b06)) (q (ReplayFast.packedGroup 6 0x374338860d203a036c9e4822f04620254027841903fa375206dc0f3204a01e4106823b01b63e5a11dc0f300e61b641ce822d1fa908c667a818d19fd01de11880dd0452016c0bb8077046624e4106805d00f201cc0e584d51f2d01de0bb805b008208a411880b501ba19c4119893900ba08ec03c8073203a409403b800b045a0b5415b816f061e46cc1968875268e222a11dc05b02ee083402e80dd079a102c80e8079204a152c7cb42318452016c0bb82310467534407942318206016c020800504620b7c09793c90c3a41942f142318452016c0bb85f7045f083473286e31cb908a62d286790045088e1278958843f08f44d6421b8aca18e4118412da142218404d812c842b237c7fc808b00c1028643891470c520282106ce631cfe063472742039c4a38740c98c9e83f7398c65f81931c9d07ce2d280228247198c08840018246000208ac115000107be2758000817702ec00041d183a200020f6c1ef00010286050800083cb090c00041e3859e000208cc1190001078668780008113022400041db923a00020ecc765000107561328000805b00b400041d3905600020e4c6df0001071e23f8000838b1c6c00041a38ef6000208ec11d0001067e4928000832f0f6c000418f85e200020c5c75f000106160e9800083071e0400041798a6e00020b7d177000105a6910800082b7483c000414fa3ba000209ed0e7000104e64478000826b3eb400041339eba0002092c5170001047e25f800081c3146400040dd8e8e000206ac7410001033628d800081731cf400040b58e9a0002058c47d000102a623d800080cb11cc00040618a8e000202dc5450001010629e8000807b14ec00040338002413401985f71e31006600c89ec804b00040f58359040e009401e805b008245dc2c6806106fa09a419e84e9057a2a340008c110a86307a030c5b3032d010601e835903d6045c107804102d1016e4638001004a016c0328207007a062c186835922ee035411c403d800200940c080610ebe02a48f98001004a060c0c08061007a02a43af9399016224a406e8001004a060c0c08061007a02a43af8359273202c4060892910ce11ec284811701e6432479640b180020d648bb858d097602c2054c001007a01848738025030606044948139015202e405a818506b223e205ac00106b245dc05a858c8173000428b8f0f034502a6000806121ce00940c1892906b202e43138e0b0b1a07ea01ec00100c21d7c0128181040e0d6409c80a9019a3cb40e28101010204d401e40cd8002009403080a9027206040808183040e0d642c680cd01c20c3c11c40e1830204040c281c72472245c246826d022e0342066c00121ce02d405cc185122e48e40e488f1000218e4485853f0d0502d6246826d0c4e1a6a054c0010ebe4022047c477000101860008025030a060c0c08929040e0d640f58139026a0c3c05480e100c2139c274833d0466023c24580cd091a1b8405a4061800204e410380a9004a06040c28183125202e48f98001004a02a40c08139040e24a40c1818501720004054802503021b6c28b820701c20c3c0c1892906b2140425d8125023e151c3a8806102de3cb40a780f2823f24540ed40b980020c3c09a811f02023c3c2578125017224542a28b9c824b01142fb8fff03c502e61de80b8823f000428080b50a2e12f425f8073000a008c27681e3080e375c430827281c3000405480250302081c1878135030a060c1ac81eb02720cc419c826f0d02038478f846b02790386000892906b204e48bb92ab0b1a09b436c80b50a2e12f42a084bf024a02e6039802304e502d601e8080815300940c083590dfa0e14099826f0ca607547824025800205e4103830f016a02a409c8025173a2dc499f4025800202e40bc8207061e02a41ac81eb027200943af815b258225542668988804b00040bc8207061e02d4054802506b204e43a88133023e0384416903e823f019c78840b982f2081c18780b5015200940f581e1023e173c05c8b9d031e0fc205cc179040e0c3c0548929016a02e47db81da817300040bc8207061e02a40f0811f0b9e07640018929016a04e428080b9267e151c28b8100817300941ac81eb1d7202e208fc179040e0c3c05481e1026a02d4012835903d6047c71c8ad504763ae433c819e83b700042a2933e823f000409c8179016a02a4103830f01c207642808003173a2b5411e811f273d07560008501207906e64e588c513d9068e10f84bc816b00042a08001015205e4103835903d604e409a830f03724aac2a181a30002150c18784bf016906e60008179040e0c3c09a8025027206e425f81bd8102189c0808f9705ca36520dcc00102f2081c187813501520d640f5850102ee06e40519269087a10a413341b983d6068e5eb8266833f045c76a41778a86000206ac543021902a6054906d000202a40128179040e0d640f58139125205dc25f83fb07fe04d418780810202076c001819f01ba3c7c1c280d4833f0004187813506b245dc10685430d12189c7cb8d951c5638ec33484de82ef24a484740a982f2081c09a80a8824b33444309238815302a409289290a1102a600081eb02f2063c092892908d600941ac81390a02040402e85f702ee01cc00e8335077e067c11e903d091a0324054808105ca068a054c8f10151068ea5781a31b3a36bc2488d468347) (q (ReplayFast.packedGroup 6 0xb52017c203005e0ef40528d010471044e00d804502fe169c0cd86750cde191477f92cd032a002411b817f04c60d54089829b0776045c181802e8293006c0bf85a703361a142be90cb025b09240e9411384c60d54a76409b83360c540a8409182ee1a1a03fc37d0451018e0d1809100c605a400483c10136044c1e58149079201fa089c58702c1026e2aa83b88123044c0cd81a3200a06f41d783bf02920194076812d091a15941f0804503664b041ca809b080e02444a288b103da377a096c0650346066c80281bd008a06cc04d83b1003a076421c812d033a04420ecc1a30226066c80281bd0762007402281b325820e5477e81d91f4619ea048c19b012107660cd8a6c8137068c089819b01c240140de83bf02920ec41d781b3008a101c07b80b5258203b418981d91ede1a5470582410136184c536409b822602d40cd80e1034640140de804503664b0418983b1080e03dc03283bf075e07647b7814901da1a547058241003a416404d8a6c83b3019447f89350d0506f600281a3080e038407b81bd1b8209720dec0450336068c8c781b380ba41aa0d1c06501ee066c842822b0346044c032817701e5068e0cd85a503c106762908c970cd6119a089c15b03361304022840701ee044c0d1906b07c2067412c41a382b6066c260804500ca03dc84281d9203e0082089c15b008a066ca0f819d01da044c1f58570812705b41f081a2808b16cc04980450293096c1d78004808b024c0cd9089204e16cc20380ed03660ebc1d8804502e6123412040458336422411a85ad033606cc1de80812112019402285b3046a0784034809320d606f41d883af043a3ff481f909d246603b4813908906fa16cc034829f002e12340a49337299606e4073812325ed06ce03281b3043a066c0348093046a42247fe903f04be3c9210ec19b00d2024c83585b303c2011403280e101ee06cc39080608367066c034809320d616cc0f0840701ee0f840d98dc11e49024e0cd80f700ca01a42d981e1210a09c4203821d0126370479283ed008a05dc2c84271a03e03ca10ec0830b0a15540cd823500d2011410e8017001a081c5378314843b066c03280f7210a16cc0f08069080e407c0d984f301d906ce0d9821d0382228a0f0c1e1219a0fcc2be8082846b066c1389005033609c42d9806501ee020c842857d219615f484f806501c203dc0308235237d09c60cd804500d2019407b817f20d6407c8424045808a076212fc0e101ee0184008809f0ea108061ec80f283b3020c8ec816c802748bc0098d1c837b0b046ed41a781161f92099cf39034e3ee203ecec700f9044e24584c4805f084c100802e819b36c40bb8dbc811300f440b407b84be4e3c03d81d9061d01ee138864101aa033439b83292132022412f938f151a044c23c86870b92170c09981bd01aa022c03d425f8226097a138c64101aa4f1212fc25f01aa09c408f81d90d724b841af938f04e60c041798b23148a082c592427381aa19049e280d503b24e3c1898271023e020412f92e106be0ca41988273077e06fa139cf1701a61c1c132427181aa033423c824900c104ce06a847904623d1438b813284373d14030417391fe086a0abc57b02e6055a137c95f08be2592136cecf142109a605a868684cb25944b6844912bd097e06a8fcc84bb03dc03f81fda3f244440fe800d0012104212cc41101d9094e03f83d8848732b40b58e548477101c07083a4806701747f9803302d108de463810c846736ac0c68db68463049408f806083fb10a4a68417986061be2017c02f132904be02e88171fe5014e0f481fc806300c402d8052806300c4029c053025e05dc0bc4221883202520bccccb00a604bc0c981771ce5020e07b80652101014e0298179010601940a781ef007e087c7b28e7a843f01940f7840701ee370403f408380a6020c0bccc511856160453b408380a6020c11083d9088e05e410f42218106016c72c408381060884723825902ee3962110c3d90106014c1e3821f16aa1d747a88d77020e36d210fcf511cf5020e0298cab198a16041d9858129ca053a029c053197605dc665405382d6014c10f822101060f62110c16b094e08840f48c3b01d908863ae83b30aa207a411b421f82d6397c0fec05b1d1502b625380ec810707a461d807f829e03b401f83b90aaa154445a405382d616d412e81e91c8d00e601c8436805301e40cd85f700ba01cc80e80370052073c0b680831a16354c6ad8cd91bb601fc1108053015a35ea041c1030cae07f466b8ccf19aa334c0418221012a3374003866f043d07f632b8095083610646af8d511a963424337805303fa40d46b040299a9a359c6868d5d0052336a0f0c5a500ca056c20391c9200a0782117c5a50152008a114c315142e0c4a014c57b03fa00a2041c4170105083603781ee83a33a0c729818d1ccd04be0e88e5e81f7330c74181af1ca503c6078828081b701ac5e5816b0a51035e4ac89a7136a26b41b289328187018c07d4077849e25ca020c22900b605dc119805d00ee1c3c020902500e60adc7f64029883200a203bc0db00ee15440bb822900b6161c079805d079a08342c48567020601e403990251bb608bc0cd801f025e188c0fc8f750f3e1e1425d8e451b46359411f84910186035a06dc0770aa205dc114805b0b0e03cc02e83cd0b121554020800501aa) (ReplayFast.packedGroup 6 0x2d407080a90002000c0c583bd0102532c9d080911c6227b200dc0e101520004001822d0036086c0e4809a803716942d780b5045a15442ad80e10152000400186450b660efc1e383cb00f20014079801b08a600f4a62820900fe0c4a00dc0e1015240541004003845a0224969820700061904044808b006a3d140218bcf1db6006c03688170101006e844803502ee015c0108089000619040218359006a05dc052808b00ae160c43e85d7023e020400d80592872081494881a5058602b4073803280b3160c1ac816f16de0692021c08906b200d40bb80030c82022c02b80a9211215c40368081023e065c0634035800602a402b80e1043619d404480f302c6000c054805701c2086c33a8451211202243388edb0c82029404583bd0782020403683a7062a3d142768fd9006a11c4114403581fa085c85d8167127e1632001c03500f6081c1de80810006006e18982ff01dd000e02b8089006a081c8448043011601ec1de808100da000c1ac80a9062a006c02c814b02dd016625292c0803702a400d4003815203841de83c10006116c207819901120d647a2808b00f60204036805706da098c16a82b70b1a034402c80af05860a346e140af9e5e032c34e835f258216d494a921f0f261d9c80d4059a02e3c5a001c08906b23d14054805729623db44288fb5041e0164001814b0522459481e4091a7422aac5408a988087010c0548090815b25944b6896f08be257a021c3eb006b029404480a9006a010c05a86850c1a175a021c043015200d484480a50112022c02b80e10436175c80180410b0615fc1098dc303f6045c0ae835904ee4ffa021c0a9006a015c011cfd702ee008a01ac043151200d2021c08900ae02a407983b50152010ca6b9471056d029602b80a9077e16941e384c50401026e31e855b015202d413486850b8646b4130823a811704f4044c20714d901660b7818f062a0caa02bc07907da015c02c80b50055016603c85f70782407c0b680e10152408484483ef077a0004040807b015e01b40c7809a80af507c03c83bd00b100ee7318e451aca08fc2488b1b16322c340ab803b1621003602b89ac8013003400493fc80e726ec4af89ed13c614545e2406f807e127a034c11703a9015602a80dd0165015604580bb024a022c01b8061094600a2029c6ff025100f668080ff026a521a01bc4af005100d60bb8028805705ec014c037005200ac0138079033600d49b481cb03d2112c02e901d1d0634146f389f30f32209c7468e0d00aa377201ac029005600f401a8914807b00a40f482c4806f00a40f4802b00f2075c162802b006a2454014c02b005201748124029805601e401b81d700a6009c162807903ae16d4002805d1a7a40740b6811900520254084827e806f00ac03c8053000a01740399025203a00dc0e8803d00d227fc09781cb043101a6029802b03a200f40028069025e1a1c335811080d3014c01581d1007a00140978e990d0e048a029c5f7005700ac0f480238056001401185b500a632dc0c68cad008a00f426294d1102e19fc08140538b6a00140d7816b1c9201a4023c0ad0989008e0238cc70b4a00ac262802b000a04640238cc7004601bc3378ccd0afa175c0298cb71ea232b463c8225044202546378007022e26b408681cd047901be01580050112011c66386850045014e0158047198e008c00280a5024e01ba023c02b00a639b40238ff51795029607b85a5014a049c0619014808f00ac0f986570b4a049c002802700de011c0858bcb04ce00f406181551a66116c73b840f0d0a15f48f38e070b3a1e9481481f9253233f2029c02b004e014c06d85a5024e07cc0c9800500de011c083810b1ac6099c750803d1bb2030c0aa845b1a56396c20780fb0062054c08b8cf681f7195c2be91e71bfa1e942ce902903f24a6467b406f8b4a03dc0f784070cde01bc1d240db80563d4409381f3000a044c052c1f301ee19bc869905880a7064c121805300d31d7406d4053805601162628039800a02b2015c02b049600e41268cc2807300e4092806101ee3d4201cc15b028100ae11780fb0056010c07d80a91d0604441db80530cb20942013c027008a36aa019c0271b560fe46d940278066009c6d083e11b6500ce01980271b4201a46db816b190a00e46d940698066009c0348da08067029401980271b422f8c2d28db310220524337821e829302942d280271b4200cc5f18db3024e204422e811381ee07f434240a58066009c6d08db702d642446424033804e36841f0815a804f044c05280f7004e0e7c22e8193190a1694019820d0045044e01383eb02b60292013c0270cd636da013c45d046636dc05284130226321401381b4822702940ad845d07da08ca052c0a51b6501a6052845d01c201847c0858100d204d2052c0a5022632140b581931b6e3d446d04113814a117401c8da10466419c6de805d00f240747e781cf19be366416e8d8f08320aac4e840a587da0f846d083eb1b6e19ac2b68c85004e07040ef87f90fee1ddc41983e703ce34442ca84591b7501a6021802a808b07a46d9402fa89a430a00dc17f0036169c0cd811321120524034902706fa00bc29c83eb1e923f5c00282db01864f52017c1130036066c0bf9089204e0df40528149200a01a405a8679008a03ac01740a5816e462a017c249045a00bc5468263112a)))) (q (q (ReplayFast.packedGroup 6 0x122005c20713c6000c10381e513d6002c0408487028a08b44af8f8d02fa00444dd886301a614ac9d3804e8023081c116895f09f201d418b81a08017081c03189788007081c0058081139a000c4af812b13c5000e00189ed0022012c4f54011801602044e686c301d2278c179803a80170ef4000800313da0a2c088816500ca278c00a814513d613e425c85f5018a2642002c00100ca04440b281f3030627ac03889e30912051427c8e7f09725314005400381c2000410384070022001407b801901024eec03289cd0e3e0444001895f00e6039497b882f0c52269c925917b1245000e000820700222734088811d134e000c7c990428033081c0088005139a03b424282888023081c008822d12bd004638f83bd00320202001c001139a0444145816503e10006116801b0022000c1a180210102000403d80428037004400183430035002e2f680828007002c06e800100f6008c010808100062c7c00888c5045a29d2011c0030022002c010808101ba21949d0822d1481000e00580210102037400193a1045a25b2001c0110016008404080dd000201ec0018301045a29d418e8365243e31a40698793063217bc29587c302e1006e01082eb010100460058021010202d4000807b001f27b411681f4801701e400580a900020924118822d001e04f4016835d03560042005c00b0036008c10380a9000209241188081045a035c027824703e9006e007822d01520004124823106b20046019816e80170044007822d015200041248231020200c40018117035614ac036800b0c4e47ec0338fc701fe382c00d4023845a0004103807b0079006e001807f12690046070800f01520004124823110a20184070822d0492000403d80a9080e405429283bf0c6e006c26e83e11c1623fc041400f8042003c03c8081045a081c011911a801f04f4001800f0352015a007c00f027a00441168021010200ac01380e901ce0b24527896506025322015c00100f6008404082f5004d0046010800100f604ec008400f80f2003c000806d006201ac015800300b2531c77f83ed03b9016603c8eff0112000403d807900b208b41c44059800201b4018800b00060e3c31a863d00b10226000802100f6022468a8010811300040188088801f000c00780010062002c036816100a6000401583e1098202640b6407980f2000202bc22d00420204000807b00ae009a014c0e1067220a2010c3bd00010046042802080030384054801101ba00a400040898152043a01ac37d006900261d8800880ff02a40a6400f8152003a03cc0310a99012607b8048802712cc009407181ee0a4a036d453000501ae05488ea80d302c40e1405d80ca4c7202cc0dd037d012e05c9102806b06041aa8311060e098c04b930313010046103822d002200d401bc03706e60d944f6403792be0d9c4b7403581c20044103822d049202a40c580d500c2131406b932306de0992008c0370022016402583010069012e07082490152012a014ca89005101660708207049202a44f6804b81aa018401484c509623f3201bc207045a25b4025895e8023081c116801100b2035c04a8003221a4e8404080370f9a1fec431805d21c2091c180804f1282058c50789db1392001c1838e2302ee387202ec9eb13c62734350800709320f8c122808c806f02a40508177006d0166001910d00b2273402e827d009d016688680030cae0c0402c8a0f13b6038c31589c880b3000c1a18ecf0d5e06044e94011840e08b402c80d70182013c28a871f0006443402e94cf06021abc113818100223b3c4ed405d800627ac4f189cd0692413c09b886280b3081c9698185009e091c43185b113d5015e07380ac809724cc4b24043a58a25ba01ec9ed12de0c041b2803480770bb418b8e70806b09b4512403380ce3ef2018c5cf000500be72e805b1d05008e07380268043020417281010db6033200ec2e5004d006e12481b10261002e0548686800702a400186450016006c343400b82ee002a00dc00b01520a941f580228023274c3608a10801708b40018645001600449159093203e0d6479640118016007409680110036007e1de804080370044001800b015241bc09680b5000602a44e180f9003640141de85d70406492418a401d800619140548f2b0c2640140414011825a002c0088679016a000c07580250626040411c90b88023000c32280a91e561a0c0798041078211ac0128cd10061002e00d80e1000602a4010800b01e6007ca048407016e02f400883cd07620ebc00e805302e5007e0548021001603cc001864501c2007c2228c5e803f000c77e800b004204b405a801f077a0f2401880a9062a2a347178c9f02d6389200fc0031dfa02a4010800b01e6428409680b5003e02f40188a8d005d00c612482d4805f020418a8e2f193e372c0dd82d8803f02a4010800b01e6428409680b501c200040018645005e0c54546801f1a5100be07080a9031e0db4034401f8006062c0548315026638bc64f8dcb1c6633bc2b781bb00963782005c021025a02d407080a90002000c322818b00f20f9402e8071203e0ef484990210016007c0b6802f014e51c405582d5062a2a34313803b1f76088470e402f80f204b405a83bd010201aca658179005d008684f812d0cf24014041801b015200842eb80310b06013c04a81ff1bb6105c6ea4021825a) (ReplayFast.packedGroup 5 0x33440058006801f00040018111010e076c05c8381070a44b4003824f134a002e09580f480130004002822d022225b40ed838504450016116800512da0004001808712de0e2c01b8095001203d4009400980020444243856b0512017c0af895504462574005895a800b0e2c116803700060c0404a84f70012001404093a1037231a4141820b13120d043c88085009e1ff41a940058012000c002800f002e289402a8989010e0d7402781eb063e00940ac82110c0a001c04780e10002047c0ac809d0786085408b93950241001e0008003012a04440038041038a03c200bc0010006025488689db010e0ef4009c103000e07140e38e44801f001400780010222443412789a4801f000400b8110800b0004004838b045a00dc08880050d3a004c0078019002e000418081110006025428a824f22761ae400e89a30902007e1de8006803b0c041c5830709c6006c295815901a610ec06f90d505ba061c0c48ba3110a134200cc00100ee0442007c001045a002400280130df60e2c007898900fa0c041c580250f920c5409f4013944a261c00c862b0c4d0016000855d045a000c1c580050032004c3be401980020e2c088824f01ad004e89788d512860f0c020400580120014007c1810602003c512827d299e1aba007c6fb006a009402a804e800b000c00289868013000406c4005a25e007c46a40038006017400940038002000c088801100060e2c002800f00120ef41e083bf0c0e014c040800307160014007800900ca060c07b84070dfa08b403480a325560d640148fa302da034c79d833d036e0d7c132828b0e0d004e00c804e8013007400491c30e2205b2004c00100ca060c07b81f301e6403c8888071001212d40098489078e174c3038114803b000437e8083029e00fc038825303c6122c1e4806f0d921df2007c001001e04440088002803700043be40198002044412a8002802f093c4db401184aa013a007c54f0002000c002815b07161d42005c0df03210016005822d000a011408f826b0101001637e8005008d002e00080030016003c059804e801f0194062400b823e020411680050016144c001848701ce0a0c0d6879280170004001838b022225bc137896d0a9e095405f4005845a038437e811f00ca101c0bb8f0100e201a40028d1d002e52c406780c90286405495581f70e5e046c0494005823e05dc038800501024aec00e40058202051c95d4003840e000c0408005001d000e1de8065000203840018207000a03dc01c80610ea2002c04f8082801700043a882d30c0618542ae89ae800b002c1de800300163da40bb8003040e002c1c086d30dfa00141718105050a)) (q (ReplayFast.packedGroup 4 0x2041de8165000e317c7a887c70eba069c74d818f1f2d002e0f9802e8013081c00289ed0012001400a89e28013002400080050006025404688690ece188c08889eb0be6278c0a2801b1e0240fc329805b02ee1ae472f84f11d09002600080030492025400289eb09f604442f980090102278c0a2870510da1fbc0058bb308a216ac242801f0925002e0008005000602544f584fb022217cc14584b9077a0592004c005045a257c4f180010006025400289eb09f604442f986fd028a1c340958705137627344318ec71d620b9c4d340078002000c0098094800b000400481110716095402780070e061bec00289d300220032003c00102220954027825700160c041c58007002e003c767822d006d005e0008111000602540038ce710de1f541a1800b00120c0423789dc8017000400480030602044404a800b000e0d0c673886f0faa005c116919912b9005e000811100160954027824f0dfa0e2c008822d01ad00467638024801f0004088800d04fa25fa005c00100120444381800513a604e40084009800200243818005059a00243818005001608b44b2400b800200241ad8703000a0e2c088910d1422067c00640098002000c0888095009a001e507800580020014004800f0222095c12a8051130e013c0f5817504fa009490a89db1d9a) (q (ReplayFast.packedGroup 1 0x40408009000a07d2000c0010006001c0bb8111077a040c000800a800f081c002800713c5002e0b2800a800f00040018005040e0024088822d03ea) (ReplayFast.packedGroup 0 0x22d040e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34196 : (runProg 6 (evenMask 217) (s34196,get4 s34196 0) p34196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h44 h60 h64 h72 h76 h78 h80 h99 h103 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s34196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3713,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1111 24),(R (R Z4871 u8 8) u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1870,Z6428,Z1870,Z1870⟩,⟨Z2764,Z7606,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z3986 u8 8) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1333,Z5328,Z1333,Z1333⟩,⟨Z2070,Z6771,Z2070,Z2070⟩,⟨(R Z2888 u88 88),(R Z7821 u44 44),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z561 u76 76),Z4418,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5568 u106 106),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7017 u44 44),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z967,(R (R Z4793 u8 8) u72 72),Z967,Z967⟩,⟨(R u93 Z1592 93),Z6008,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2551 113),Z7310,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1154 24),(R (R Z4899 u8 8) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1948,Z6540,Z1948,Z1948⟩,⟨Z2783,Z7692,Z2783,Z2783⟩⟩,⟨⟨Z292,(R (R Z4031 u8 8) u72 72),Z292,Z292⟩,⟨Z1357,Z5384,Z1357,Z1357⟩,⟨(R (R Z2211 u35 35) u44 44),Z6833,(R (R Z2211 u35 35) u44 44),(R (R Z2211 u35 35) u44 44)⟩,⟨(R u60 Z2958 60),Z7846,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z724,Z4535,Z724,Z724⟩,⟨(R u29 Z1475 29),Z5654,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2421 109),(R Z7094 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3229⟩,⟨⟨Z992,(R (R Z4812 u8 8) u72 72),Z992,Z992⟩,⟨Z1723,Z6108,Z1723,Z1723⟩,⟨(R u113 Z2602 113),(R Z7361 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1199 u88 88),Z5245,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1974,Z6624,Z1974,Z1974⟩,⟨(R u103 Z2821 103),(R Z7729 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z347 u72 72),Z4218,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1391,Z5439,Z1391,Z1391⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6867 u44 44),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u60 Z3006 60)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4687,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),Z5723,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2479 80),(R Z7169 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3298⟩,⟨⟨(R u24 Z1008 24),(R (R (R Z4831 u8 8) u72 72) u106 106),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6196,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2651,Z7491,Z2651,Z2651⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),Z5281,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2042,(R Z6688 u64 64),Z2042,Z2042⟩,⟨(R u24 Z2847 24),(R Z7799 u44 44),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u12 Z513 12),Z4326,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1412,(R Z5493 u106 106),Z1412,Z1412⟩,⟨(R u109 Z2318 109),Z6946,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3051⟩,⟨⟨Z924,(R (R Z4774 u8 8) u72 72),Z924,Z924⟩,⟨(R u29 Z1554 29),Z5816,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),Z7253,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3325⟩,⟨⟨(R Z1040 u88 88),(R (R Z4850 u8 8) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u99 Z1846 99),Z6288,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2708 113),(R Z7548 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1131,(R (R (R Z4883 u8 8) u72 72) u106 106),Z1131,Z1131⟩,⟨(R u109 Z1905 109),Z6444,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2771,(R Z7612 u44 44),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3995 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1342,Z5339,Z1342,Z1342⟩,⟨(R u109 Z2121 109),Z6795,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2892 u88 88),(R Z7825 u44 44),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u12 Z568 12),Z4450,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1444,Z5587,Z1444,Z1444⟩,⟨Z2382,Z7043,Z2382,Z2382⟩,(R Z3181 u64 64)⟩,⟨⟨Z971,(R (R Z4798 u8 8) u72 72),Z971,Z971⟩,⟨Z1604,Z6024,Z1604,Z1604⟩,⟨(R u113 Z2555 113),Z7317,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1164,Z5208,Z1164,Z1164⟩,⟨Z1956,Z6548,Z1956,Z1956⟩,⟨Z2787,Z7707,Z2787,Z2787⟩⟩,⟨⟨Z314,(R (R Z4042 u8 8) u72 72),Z314,Z314⟩,⟨Z1368,(R Z5401 u106 106),Z1368,Z1368⟩,⟨Z2218,(R Z6841 u44 44),Z2218,Z2218⟩,⟨Z2979,(R Z7851 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R Z748 u16 16),(R Z4563 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1484 93),(R Z5673 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,(R Z7121 u44 44),Z2435,Z2435⟩,(R Z3235 u64 64)⟩,⟨⟨(R u24 Z996 24),(R (R Z4816 u8 8) u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1735,Z6132,Z1735,Z1735⟩,⟨(R u113 Z2612 113),Z7374,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3501⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,⟨(R u24 Z1205 24),(R Z5251 u106 106),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u103 (R u99 Z2008 99) 103),(R Z6640 u44 44),(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2828,(R Z7747 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z441 65),Z4239,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,Z5453,Z1396,Z1396⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6876,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3037⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4706,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1509 29),Z5742,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),(R Z7187 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3305⟩,⟨⟨Z1019,(R (R Z4836 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6220,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2666,(R Z7500 u64 64),Z2666,Z2666⟩,Z3596⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3876,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u93 Z1292 93),(R Z5296 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6704,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u24 Z2856 24),Z7803,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u12 Z522 12),Z4347,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u12 Z1416 12),Z5523,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2323 109),Z6953,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u60 Z3067 60)⟩,⟨⟨Z930,(R (R Z4779 u8 8) u72 72),Z930,Z930⟩,⟨(R u29 Z1564 29),Z5956,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2523 49),Z7267,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3335⟩,⟨⟨Z1065,(R (R Z4855 u8 8) u72 72),Z1065,Z1065⟩,⟨(R u99 Z1851 99),Z6364,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2720 113),(R Z7556 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z4888 u8 8) u72 72) u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1917 109),(R Z6508 u44 44),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2775,Z7623,Z2775,Z2775⟩⟩,⟨⟨Z247,(R (R Z4007 u8 8) u72 72),Z247,Z247⟩,⟨Z1347,(R Z5345 u106 106),Z1347,Z1347⟩,⟨Z2156,Z6807,Z2156,Z2156⟩,⟨(R u113 Z2927 113),(R (R Z7831 u44 44) u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4486 u106 106),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5618 u106 106),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2394 45),(R Z7067 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3196⟩,⟨⟨Z982,(R (R Z4802 u8 8) u72 72),Z982,Z982⟩,⟨Z1639,Z6064,Z1639,Z1639⟩,⟨Z2574,Z7345,Z2574,Z2574⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1190,Z5221,Z1190,Z1190⟩,⟨Z1963,Z6564,Z1963,Z1963⟩,⟨(R Z2810 u39 39),(R Z7713 u44 44),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4190,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1380,Z5422,Z1380,Z1380⟩,⟨Z2225,Z6857,Z2225,Z2225⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨(R u80 Z757 80),Z4618,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1489 93),Z5693,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7148,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3258⟩,⟨⟨(R u24 Z1000 24),(R (R Z4821 u8 8) u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1751,Z6152,Z1751,Z1751⟩,⟨(R u113 Z2616 113),(R Z7381 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1212 24),Z5257,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6656,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u103 Z2832 103),(R Z7752 u44 44),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z455 u77 77),Z4254,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1403,Z5464,Z1403,Z1403⟩,⟨(R u45 Z2304 45),Z6887,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3043⟩,⟨⟨Z894,Z4730,Z894,Z894⟩,⟨(R u93 Z1530 93),(R Z5796 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),Z7217,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3312 u124 124)⟩,⟨⟨Z1029,(R (R Z4840 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1830,Z6252,Z1830,Z1830⟩,⟨(R Z2675 u124 124),Z7520,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3880,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1307,Z5308,Z1307,Z1307⟩,⟨(R u103 Z2057 103),Z6734,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2868,Z7810,Z2868,Z2868⟩⟩,⟨⟨Z551,Z4366,Z551,Z551⟩,⟨(R u60 Z1422 60),Z5531,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2330 45),Z6987,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z934,(R (R Z4784 u8 8) u72 72),Z934,Z934⟩,⟨(R u29 Z1568 29),Z5976,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2527 49),(R Z7275 u44 44),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3352⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z4861 u8 8) u72 72) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1855,Z6388,Z1855,Z1855⟩,⟨Z2743,(R Z7565 u64 64),Z2743,Z2743⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1147 u88 88),(R (R Z4893 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1937,Z6524,Z1937,Z1937⟩,⟨Z2779,(R Z7631 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u78 Z282 78),(R (R (R Z4022 u8 8) u72 72) u106 106),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1353,Z5372,Z1353,Z1353⟩,⟨(R Z2160 u44 44),(R Z6817 u64 64),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2939 113),(R Z7839 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4498,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1469 29),(R Z5636 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7089,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3207⟩,⟨⟨Z988,(R (R Z4807 u8 8) u72 72),Z988,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6084,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),(R Z7352 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1195 u88 88),(R Z5228 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1969,Z6608,Z1969,Z1969⟩,⟨Z2817,(R (R Z7717 u44 44) u64 64),Z2817,Z2817⟩⟩,⟨⟨Z343,Z4203,Z343,Z343⟩,⟨Z1384,Z5430,Z1384,Z1384⟩,⟨(R u99 Z2232 99),(R Z6863 u44 44),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z2999⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4666 u106 106),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 Z1495 93),Z5707,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2473,(R Z7155 u44 44),Z2473,Z2473⟩,Z3263⟩,⟨⟨Z1004,(R (R Z4826 u8 8) u72 72),Z1004,Z1004⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z6168 u64 64),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u60 Z2639 60),Z7390,(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5275,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z6672 u64 64),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2841,(R Z7762 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z491 78),Z4310,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1408,(R Z5474 u106 106),Z1408,Z1408⟩,⟨(R u109 Z2313 109),Z6909,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3047 u124 124)⟩,⟨⟨Z920,(R (R Z4770 u8 8) u72 72),Z920,Z920⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5803,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2511 113),(R Z7247 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3316 u124 124)⟩,⟨⟨(R Z1036 u88 88),(R (R Z4845 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1839 u35 35) u44 44),Z6272,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨(R Z2679 u124 124),(R Z7530 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3885,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1327,Z5314,Z1327,Z1327⟩,⟨(R u103 Z2062 103),(R Z6747 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2877,(R Z7816 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z557,Z4383,Z557,Z557⟩,⟨(R u60 Z1426 60),Z5550,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2335 45),(R Z7009 u44 44),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z958,(R (R Z4788 u8 8) u72 72),Z958,Z958⟩,⟨(R u93 Z1582 93),Z5992,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2531 49),(R Z7282 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3372⟩,⟨⟨Z1095,(R (R Z4866 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1861,Z6408,Z1861,Z1861⟩,⟨Z2754,(R Z7587 u64 64),Z2754,Z2754⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1114,(R (R Z4872 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1871,Z6432,Z1871,Z1871⟩,⟨Z2768,Z7607,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3990 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1335,Z5330,Z1335,Z1335⟩,⟨(R Z2082 u72 72),(R Z6772 u44 44),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2889 u88 88),(R (R Z7822 u44 44) u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z562 u76 76),Z4431,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5570 u106 106),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2363 109),(R Z7019 u44 44),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3158⟩,⟨⟨Z968,(R (R Z4794 u8 8) u72 72),Z968,Z968⟩,⟨(R u93 Z1593 93),Z6012,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),(R Z7313 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1155 24),(R (R Z4900 u8 8) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1951,(R Z6541 u44 44),Z1951,Z1951⟩,⟨Z2784,(R Z7696 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4034 u8 8) u72 72),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1358,Z5386,Z1358,Z1358⟩,⟨(R Z2212 u44 44),Z6837,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z2959 60),(R Z7847 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z745 u16 16),Z4538,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1476 29),(R Z5656 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7099,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z993,(R (R Z4813 u8 8) u72 72),Z993,Z993⟩,⟨Z1725,Z6116,Z1725,Z1725⟩,⟨(R u113 Z2603 113),(R Z7370 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1200,Z5246,Z1200,Z1200⟩,⟨Z1975,(R Z6628 u64 64),Z1975,Z1975⟩,⟨Z2822,(R Z7731 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u1 Z408 1),(R Z4227 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1392,Z5441,Z1392,Z1392⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z6868 u44 44) u64 64),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4691,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),Z5724,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2480 80),(R Z7172 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3299⟩,⟨⟨Z1009,(R (R Z4832 u8 8) u72 72),Z1009,Z1009⟩,⟨(R u99 Z1799 99),(R Z6208 u44 44),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2660,(R Z7494 u44 44),Z2660,Z2660⟩,Z3575⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3873,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u93 Z1281 93),Z5283,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2044,Z6692,Z2044,Z2044⟩,⟨(R u24 Z2850 24),(R Z7800 u44 44),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u12 Z517 12),Z4331,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1413,Z5508,Z1413,Z1413⟩,⟨(R u109 Z2319 109),Z6948,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u60 Z3054 60)⟩,⟨⟨Z925,(R (R Z4775 u8 8) u72 72),Z925,Z925⟩,⟨(R u29 Z1555 29),(R Z5849 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),(R Z7256 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3328⟩,⟨⟨(R Z1041 u88 88),(R (R (R Z4852 u8 8) u72 72) u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u99 Z1847 99),(R Z6292 u64 64),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2713 113),(R Z7549 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1139,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1139,Z1139⟩,⟨(R u109 Z1906 109),(R Z6448 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2772,(R Z7614 u44 44),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3998 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,Z5340,Z1343,Z1343⟩,⟨(R u109 Z2122 109),(R Z6799 u44 44),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),(R (R Z7826 u44 44) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z573 12),Z4454,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1450,Z5599,Z1450,Z1450⟩,⟨(R u45 Z2383 45),Z7045,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z979,(R (R Z4799 u8 8) u72 72),Z979,Z979⟩,⟨Z1606,(R Z6028 u64 64),Z1606,Z1606⟩,⟨(R u113 Z2556 113),Z7318,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,Z5210,Z1167,Z1167⟩,⟨Z1957,Z6552,Z1957,Z1957⟩,⟨Z2789,Z7709,Z2789,Z2789⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4043 u8 8) u72 72),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1369,Z5417,Z1369,Z1369⟩,⟨(R u99 Z2220 99),Z6843,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z2990⟩,⟨⟨Z750,Z4583,Z750,Z750⟩,⟨(R u93 Z1485 93),Z5678,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7136 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3237⟩,⟨⟨Z997,(R (R Z4817 u8 8) u72 72),Z997,Z997⟩,⟨Z1736,Z6140,Z1736,Z1736⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z7376 u64 64),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1206 24),Z5253,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u103 (R u99 Z2009 99) 103),(R Z6644 u44 44),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u103 Z2829 103),(R Z7748 u44 44),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4246,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z5455,Z1400,Z1400⟩,⟨(R u45 Z2297 45),(R Z6877 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3038⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4714,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),Z5752,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2491 49),Z7205,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3306⟩,⟨⟨Z1023,(R (R Z4837 u8 8) u72 72),Z1023,Z1023⟩,⟨(R u103 (R u99 Z1810 99) 103),Z6224,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2667,(R Z7515 u44 44),Z2667,Z2667⟩,Z3613⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,⟨(R u93 Z1293 93),(R Z5297 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z6708 u64 64),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u24 Z2859 24),Z7804,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z529,Z4350,Z529,Z529⟩,⟨(R u60 Z1417 60),(R Z5525 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2325 109),Z6982,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨Z931,(R (R Z4780 u8 8) u72 72),Z931,Z931⟩,⟨(R u29 Z1565 29),Z5960,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2524 49),Z7270,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3339⟩,⟨⟨(R u93 Z1070 93),(R (R Z4857 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u99 Z1852 99),(R Z6376 u44 44),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2731,Z7559,Z2731,Z2731⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1144 u88 88),(R (R Z4889 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,Z6512,Z1924,Z1924⟩,⟨Z2776,Z7625,Z2776,Z2776⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4011 u8 8) u72 72),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1348,Z5350,Z1348,Z1348⟩,⟨(R Z2157 u44 44),Z6810,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2928 113),(R (R Z7832 u44 44) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4487 u106 106),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5619,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2395 45),Z7082,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3198⟩,⟨⟨Z984,(R (R Z4803 u8 8) u72 72),Z984,Z984⟩,⟨(R u80 Z1642 80),Z6072,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2575,(R Z7346 u44 44),Z2575,Z2575⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1191,Z5223,Z1191,Z1191⟩,⟨Z1966,(R Z6568 u64 64),Z1966,Z1966⟩,⟨(R Z2812 u39 39),(R Z7714 u44 44),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z340,Z4194,Z340,Z340⟩,⟨Z1381,(R Z5424 u106 106),Z1381,Z1381⟩,⟨(R u99 Z2229 99),Z6858,(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R u80 Z758 80),(R Z4651 u106 106),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1490 93),Z5697,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z7151 u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3259⟩,⟨⟨(R u24 Z1001 24),(R (R Z4822 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1759 u97 97) u106 106),Z6156,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R (R Z7382 u44 44) u64 64),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3858,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1214 24),Z5259,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6660,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u103 Z2833 103),(R (R Z7753 u44 44) u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z459,Z4258,Z459,Z459⟩,⟨Z1404,Z5469,Z1404,Z1404⟩,⟨(R u45 Z2305 45),Z6903,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3044⟩,⟨⟨Z906,Z4731,Z906,Z906⟩,⟨(R u93 Z1531 93),(R Z5798 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z7219,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3313 u124 124)⟩,⟨⟨Z1030,(R (R (R Z4842 u8 8) u72 72) u106 106),Z1030,Z1030⟩,⟨Z1831,Z6256,Z1831,Z1831⟩,⟨(R Z2676 u124 124),(R Z7521 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3618⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3881,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1321,Z5309,Z1321,Z1321⟩,⟨(R u103 Z2058 103),Z6735,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2869,(R Z7811 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z554,Z4370,Z554,Z554⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5533,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2331 45),(R Z6991 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z936,(R (R Z4785 u8 8) u72 72),Z936,Z936⟩,⟨(R u29 Z1569 29),Z5980,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2528 49),(R Z7276 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3353⟩,⟨⟨(R u93 Z1083 93),(R (R Z4862 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1858,Z6392,Z1858,Z1858⟩,⟨Z2748,(R Z7581 u44 44),Z2748,Z2748⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,(R (R Z4894 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1940,Z6525,Z1940,Z1940⟩,⟨Z2780,Z7689,Z2780,Z2780⟩⟩,⟨⟨Z283,(R (R (R Z4023 u8 8) u72 72) u106 106),Z283,Z283⟩,⟨Z1354,Z5373,Z1354,Z1354⟩,⟨(R Z2162 u44 44),Z6829,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2942,(R Z7841 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4506,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1471 29),(R Z5637 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2411 109),Z7091,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3208⟩,⟨⟨Z989,(R (R Z4808 u8 8) u72 72),Z989,Z989⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6088,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),Z7354,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1196 u88 88),Z5233,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1971,Z6612,Z1971,Z1971⟩,⟨Z2818,Z7724,Z2818,Z2818⟩⟩,⟨⟨(R u103 Z344 103),Z4206,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1385,Z5432,Z1385,Z1385⟩,⟨(R u99 Z2235 99),(R Z6864 u44 44),(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R u60 Z3000 60)⟩,⟨⟨(R u80 Z813 80),(R Z4667 u106 106),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1497 93),(R Z5718 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2474 80),(R (R Z7157 u44 44) u64 64),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3292⟩,⟨⟨Z1005,(R (R Z4827 u8 8) u72 72),Z1005,Z1005⟩,⟨(R (R Z1763 u97 97) u106 106),Z6180,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u60 Z2645 60),(R Z7394 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5276,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u103 Z2027 103),Z6676,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2843,(R Z7765 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z502 78),Z4314,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1409,Z5475,Z1409,Z1409⟩,⟨(R u109 Z2314 109),Z6911,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3048 u124 124)⟩,⟨⟨Z921,(R (R Z4771 u8 8) u72 72),Z921,Z921⟩,⟨(R u93 Z1535 93),Z5805,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),Z7249,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3318⟩,⟨⟨(R Z1037 u88 88),(R (R Z4847 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1842 u35 35) u44 44),Z6276,(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨(R Z2680 u124 124),(R Z7539 u44 44),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3886,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1328,Z5316,Z1328,Z1328⟩,⟨(R u103 Z2064 103),Z6756,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2880,(R Z7818 u44 44),Z2880,Z2880⟩⟩,⟨⟨Z558,Z4399,Z558,Z558⟩,⟨(R u60 Z1428 60),(R Z5552 u106 106),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2337 45),Z7011,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z959,(R (R Z4789 u8 8) u72 72),Z959,Z959⟩,⟨(R u93 Z1583 93),Z6000,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2532 49),Z7285,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3373⟩,⟨⟨(R u24 Z1096 24),(R (R Z4867 u8 8) u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1862,Z6412,Z1862,Z1862⟩,⟨Z2757,(R Z7590 u44 44),Z2757,Z2757⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1127,(R (R Z4874 u8 8) u72 72),Z1127,Z1127⟩,⟨(R u45 Z1879 45),Z6436,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2769,Z7608,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3991 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1337,Z5331,Z1337,Z1337⟩,⟨Z2083,(R Z6778 u64 64),Z2083,Z2083⟩,⟨(R Z2890 u88 88),(R Z7823 u44 44),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4443 u106 106),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1440,(R Z5571 u106 106),Z1440,Z1440⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7021 u44 44) u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z969,(R (R Z4795 u8 8) u72 72),Z969,Z969⟩,⟨(R u93 Z1594 93),Z6016,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),Z7314,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1158 24),(R (R Z4903 u8 8) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1953,(R Z6543 u44 44),Z1953,Z1953⟩,⟨Z2785,(R Z7705 u44 44),Z2785,Z2785⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4035 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1359,Z5388,Z1359,Z1359⟩,⟨(R (R Z2214 u35 35) u44 44),(R Z6838 u64 64),(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨(R u60 Z2962 60),(R Z7848 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z746 u16 16),Z4547,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1477 29),Z5657,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7100 u44 44),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u24 Z994 24),(R (R Z4814 u8 8) u72 72),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1729,Z6120,Z1729,Z1729⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7372,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1202 24),Z5247,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1976,(R Z6632 u44 44),Z1976,Z1976⟩,⟨(R u103 Z2823 103),(R Z7741 u44 44),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4234,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z5442,Z1394,Z1394⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6869,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3018⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4702,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),(R Z5736 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2481 80),Z7180,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3300⟩,⟨⟨Z1017,(R (R Z4833 u8 8) u72 72),Z1017,Z1017⟩,⟨(R u99 Z1800 99),Z6212,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2661,Z7495,Z2661,Z2661⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1286 93),Z5284,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,Z6696,Z2047,Z2047⟩,⟨Z2852,(R Z7801 u44 44),Z2852,Z2852⟩⟩,⟨⟨(R u12 Z518 12),Z4334,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1414,Z5512,Z1414,Z1414⟩,⟨(R u109 Z2320 109),Z6949,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u60 Z3056 60)⟩,⟨⟨Z926,(R (R (R Z4777 u8 8) u72 72) u106 106),Z926,Z926⟩,⟨(R u29 Z1556 29),(R Z5852 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z7265 u44 44),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3331⟩,⟨⟨Z1042,(R (R Z4853 u8 8) u72 72),Z1042,Z1042⟩,⟨(R u99 Z1848 99),Z6352,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2714 113),(R Z7550 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1140,(R (R (R Z4885 u8 8) u72 72) u106 106),Z1140,Z1140⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6496,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2773,(R (R Z7617 u44 44) u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4002 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1344,Z5341,Z1344,Z1344⟩,⟨(R u109 Z2128 109),Z6800,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2907 49),(R (R Z7829 u44 44) u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z579 12),Z4463,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1460 u76 76),(R Z5601 u106 106),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2385 45),Z7047,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3183⟩,⟨⟨Z980,(R (R Z4800 u8 8) u72 72),Z980,Z980⟩,⟨(R (R Z1629 u16 16) u64 64),Z6048,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),Z7330,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1186,Z5213,Z1186,Z1186⟩,⟨Z1961,Z6556,Z1961,Z1961⟩,⟨Z2796,(R Z7711 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4046 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1370,Z5419,Z1370,Z1370⟩,⟨(R u99 Z2223 99),(R Z6847 u64 64),(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨(R u80 Z755 80),Z4587,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1486 93),(R Z5691 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7145 u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3242⟩,⟨⟨Z998,(R (R (R Z4819 u8 8) u72 72) u106 106),Z998,Z998⟩,⟨Z1737,(R Z6144 u44 44),Z1737,Z1737⟩,⟨(R u113 Z2614 113),(R Z7377 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1208 24),Z5254,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u103 (R u99 Z2010 99) 103),(R Z6648 u44 44),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u103 Z2830 103),(R Z7749 u44 44),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4247,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,(R Z5457 u106 106),Z1401,Z1401⟩,⟨(R u45 Z2298 45),(R Z6880 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3041⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4718,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5772 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2495 49),Z7209,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3310⟩,⟨⟨Z1024,(R (R Z4838 u8 8) u72 72),Z1024,Z1024⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z6232 u64 64),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2670,Z7516,Z2670,Z2670⟩,Z3614⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3878,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1299 93),Z5298,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6712 u64 64),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2861 u64 64),(R Z7807 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z531,Z4354,Z531,Z531⟩,⟨(R u12 Z1419 12),Z5528,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6984,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z932,(R (R Z4782 u8 8) u72 72),Z932,Z932⟩,⟨(R u29 Z1566 29),Z5964,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2525 49),(R Z7271 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3341⟩,⟨⟨(R u93 Z1076 93),(R (R Z4858 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u99 Z1853 99),Z6380,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2734,(R Z7560 u64 64),Z2734,Z2734⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1145 u88 88),(R (R Z4890 u8 8) u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1930,Z6516,Z1930,Z1930⟩,⟨Z2777,(R Z7626 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4014 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1349,Z5353,Z1349,Z1349⟩,⟨(R Z2158 u44 44),(R Z6811 u44 44),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2933 113),Z7833,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4491,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5621,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2398 45),Z7085,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3205⟩,⟨⟨Z985,(R (R Z4804 u8 8) u72 72),Z985,Z985⟩,⟨(R u80 Z1651 80),(R Z6076 u44 44),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2576 49),Z7350,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1192,Z5225,Z1192,Z1192⟩,⟨Z1967,(R Z6601 u44 44),Z1967,Z1967⟩,⟨Z2815,(R Z7715 u44 44),Z2815,Z2815⟩⟩,⟨⟨(R u103 Z341 103),Z4195,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1382,Z5427,Z1382,Z1382⟩,⟨(R u99 Z2230 99),Z6860,(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R Z2997 u106 106)⟩,⟨⟨(R Z776 u77 77),(R Z4654 u106 106),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1492 93),Z5700,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2468 80),(R Z7152 u44 44),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3260⟩,⟨⟨(R u24 Z1002 24),(R (R Z4824 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R Z1760 u97 97) u106 106),Z6160,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨Z2628,Z7383,Z2628,Z2628⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3859,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1216 24),(R Z5261 u106 106),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6664,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2835,(R Z7758 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R u12 Z475 12),Z4266,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1406,Z5471,Z1406,Z1406⟩,⟨(R u45 Z2306 45),Z6904,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3045⟩,⟨⟨Z907,(R (R Z4768 u8 8) u72 72),Z907,Z907⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5800 u106 106),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2508 113),Z7240,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3314⟩,⟨⟨Z1031,(R (R Z4843 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1834,Z6264,Z1834,Z1834⟩,⟨Z2677,(R Z7524 u44 44),Z2677,Z2677⟩,Z3619⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3882,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1322,Z5312,Z1322,Z1322⟩,⟨(R u103 Z2059 103),Z6743,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2871,Z7813,Z2871,Z2871⟩⟩,⟨⟨Z555,Z4374,Z555,Z555⟩,⟨Z1424,Z5542,Z1424,Z1424⟩,⟨(R u45 Z2332 45),(R Z6994 u44 44),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z941,(R (R Z4786 u8 8) u72 72),Z941,Z941⟩,⟨(R u93 Z1580 93),Z5988,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),(R (R Z7277 u44 44) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3357⟩,⟨⟨(R u93 Z1088 93),(R (R Z4863 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1859,Z6396,Z1859,Z1859⟩,⟨Z2749,Z7582,Z2749,Z2749⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3760,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 Z1149 24),(R (R Z4896 u8 8) u72 72),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1943,Z6528,Z1943,Z1943⟩,⟨Z2781,(R Z7690 u44 44),Z2781,Z2781⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4027 u8 8) u72 72),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1355,Z5378,Z1355,Z1355⟩,⟨Z2189,Z6831,Z2189,Z2189⟩,⟨Z2946,Z7844,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4527 u106 106),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1472 29),Z5648,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7092,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3209⟩,⟨⟨(R u24 Z990 24),(R (R Z4809 u8 8) u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6092,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),(R Z7355 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1197 u88 88),Z5234,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1972,Z6616,Z1972,Z1972⟩,⟨(R u103 Z2819 103),Z7725,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z345 103),Z4207,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1388,Z5433,Z1388,Z1388⟩,⟨Z2238,(R Z6865 u44 44),Z2238,Z2238⟩,(R u60 Z3004 60)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4670 u106 106),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5719,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u80 Z2477 80),Z7165,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3293⟩,⟨⟨(R u24 Z1006 24),(R (R Z4828 u8 8) u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6184,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u60 Z2646 60),(R Z7397 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3570⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3864,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z5278 u106 106),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2030,Z6680,Z2030,Z2030⟩,⟨(R u24 Z2844 24),(R Z7797 u44 44),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4318,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1410,Z5479,Z1410,Z1410⟩,⟨(R u109 Z2315 109),Z6912,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3049 u124 124)⟩,⟨⟨Z922,(R (R Z4772 u8 8) u72 72),Z922,Z922⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5806,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2514 113),Z7251,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3319⟩,⟨⟨(R Z1038 u88 88),(R (R Z4848 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1843 u35 35) u44 44),Z6280,(R (R Z1843 u35 35) u44 44),(R (R Z1843 u35 35) u44 44)⟩,⟨(R u49 Z2682 49),(R Z7545 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3635⟩⟩,⟨⟨⟨Z194,(R (R Z3982 u8 8) u72 72),Z194,Z194⟩,⟨Z1329,Z5317,Z1329,Z1329⟩,⟨Z2067,(R Z6757 u44 44),Z2067,Z2067⟩,⟨Z2883,(R Z7819 u44 44),Z2883,Z2883⟩⟩,⟨⟨(R Z559 u76 76),Z4402,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5555,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2357 109),(R Z7015 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z960,(R (R Z4790 u8 8) u72 72),Z960,Z960⟩,⟨(R u93 Z1590 93),(R Z6001 u44 44),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),(R Z7291 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3375⟩,⟨⟨(R u24 Z1107 24),(R (R (R Z4869 u8 8) u72 72) u106 106),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1863,Z6420,Z1863,Z1863⟩,⟨Z2762,(R Z7596 u64 64),Z2762,Z2762⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,(R (R Z4875 u8 8) u72 72),Z1128,Z1128⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6440,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2770,(R Z7611 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3994 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,Z5334,Z1341,Z1341⟩,⟨(R u45 Z2084 45),Z6793,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2891 u88 88),(R Z7824 u44 44),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u12 Z567 12),Z4447,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1441,Z5586,Z1441,Z1441⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7029,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R Z3180 u64 64)⟩,⟨⟨Z970,(R (R Z4797 u8 8) u72 72),Z970,Z970⟩,⟨(R u93 Z1595 93),Z6020,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2554 113),Z7316,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1161,Z5207,Z1161,Z1161⟩,⟨Z1954,(R Z6544 u44 44),Z1954,Z1954⟩,⟨Z2786,Z7706,Z2786,Z2786⟩⟩,⟨⟨Z300,(R (R Z4041 u8 8) u72 72),Z300,Z300⟩,⟨Z1360,Z5389,Z1360,Z1360⟩,⟨(R u99 Z2217 99),Z6840,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2965,(R Z7850 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R Z747 u16 16),Z4551,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1483 29),Z5670,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2424 109),(R Z7106 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u24 Z995 24),(R (R Z4815 u8 8) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1730,Z6128,Z1730,Z1730⟩,⟨(R u113 Z2605 113),Z7373,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3500⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,⟨(R u24 Z1203 24),Z5249,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 (R u99 Z2004 99) 103),(R Z6636 u44 44),(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u103 Z2827 103),Z7743,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4235,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,Z5445,Z1395,Z1395⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6873 u64 64),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3025⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4703,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),(R Z5737 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2482,(R Z7181 u44 44),Z2482,Z2482⟩,Z3304⟩,⟨⟨Z1018,(R (R Z4834 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6216,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2664,Z7499,Z2664,Z2664⟩,Z3591⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3875,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u93 Z1287 93),(R Z5294 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2051 u39 39),(R Z6700 u64 64),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u24 Z2853 24),(R (R Z7802 u44 44) u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4343 u106 106),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1415,Z5522,Z1415,Z1415⟩,⟨(R u109 Z2322 109),(R Z6952 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u60 Z3061 60)⟩,⟨⟨Z927,(R (R Z4778 u8 8) u72 72),Z927,Z927⟩,⟨(R u29 Z1557 29),Z5868,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2522,Z7266,Z2522,Z2522⟩,Z3333⟩,⟨⟨(R u29 Z1044 29),(R (R Z4854 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u99 Z1849 99),Z6360,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u113 Z2719 113),(R (R Z7551 u44 44) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z4887 u8 8) u72 72) u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6504,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2774,(R Z7622 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4006 u8 8) u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1346,Z5342,Z1346,Z1346⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6805 u64 64),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u113 Z2921 113),(R Z7830 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4477,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5615,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2386 45),Z7054,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3195⟩,⟨⟨Z981,(R (R Z4801 u8 8) u72 72),Z981,Z981⟩,⟨(R u80 Z1638 80),Z6052,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2558 113),(R Z7331 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1187,(R Z5215 u106 106),Z1187,Z1187⟩,⟨Z1962,Z6560,Z1962,Z1962⟩,⟨Z2802,(R Z7712 u44 44),Z2802,Z2802⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z4047 u8 8) u72 72),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1376,Z5421,Z1376,Z1376⟩,⟨(R u99 Z2224 99),(R Z6856 u44 44),(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u80 Z756 80),(R Z4595 u106 106),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1488 93),(R Z5692 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7147,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3255⟩,⟨⟨Z999,(R (R Z4820 u8 8) u72 72),Z999,Z999⟩,⟨Z1750,Z6148,Z1750,Z1750⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z7380 u44 44),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3852,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1210 24),Z5256,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u103 Z2013 103),(R (R Z6652 u44 44) u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2831,(R Z7751 u44 44),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z452 65),Z4251,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1402,Z5462,Z1402,Z1402⟩,⟨(R u45 Z2302 45),Z6884,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3042⟩,⟨⟨Z883,Z4719,Z883,Z883⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5788,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2505 49),(R Z7214 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3311 u124 124)⟩,⟨⟨Z1025,(R (R Z4839 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1818,Z6240,Z1818,Z1818⟩,⟨Z2673,Z7517,Z2673,Z2673⟩,Z3615⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3879,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1304,Z5302,Z1304,Z1304⟩,⟨(R Z2056 u8 8),(R Z6730 u64 64),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2867,Z7808,Z2867,Z2867⟩⟩,⟨⟨Z550,Z4362,Z550,Z550⟩,⟨(R u60 Z1420 60),Z5530,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2329,(R Z6985 u44 44),Z2329,Z2329⟩,(R u60 (R Z3076 u44 44) 60)⟩,⟨⟨Z933,(R (R Z4783 u8 8) u72 72),Z933,Z933⟩,⟨(R u29 Z1567 29),Z5968,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2526 49),(R Z7272 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3351⟩,⟨⟨(R u93 Z1077 93),(R (R Z4859 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u99 Z1854 99),Z6384,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2742,(R Z7563 u64 64),Z2742,Z2742⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,(R (R Z4892 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1936,Z6520,Z1936,Z1936⟩,⟨Z2778,(R Z7629 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4015 u8 8) u72 72),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1351,Z5362,Z1351,Z1351⟩,⟨(R Z2159 u44 44),Z6812,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2934 113),Z7835,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4494,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1468 29),Z5623,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2409 109),(R Z7088 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3206⟩,⟨⟨Z986,(R (R (R Z4806 u8 8) u72 72) u106 106),Z986,Z986⟩,⟨(R Z1654 u88 88),Z6080,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2577 49),Z7351,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3803,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,Z5226,Z1193,Z1193⟩,⟨Z1968,(R Z6604 u44 44),Z1968,Z1968⟩,⟨(R u103 Z2816 103),(R Z7716 u44 44),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z342 103),Z4198,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1383,Z5429,Z1383,Z1383⟩,⟨Z2231,(R Z6862 u64 64),Z2231,Z2231⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4659 u106 106),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u93 Z1493 93),Z5701,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2472,(R Z7154 u44 44),Z2472,Z2472⟩,Z3261⟩,⟨⟨Z1003,(R (R Z4825 u8 8) u72 72),Z1003,Z1003⟩,⟨(R Z1761 u97 97),Z6164,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u60 Z2633 60),(R Z7387 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1219 24),(R Z5270 u106 106),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6668,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2840,Z7761,Z2840,Z2840⟩⟩,⟨⟨(R Z484 u14 14),(R Z4287 u106 106),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1407,Z5472,Z1407,Z1407⟩,⟨(R u45 Z2312 45),Z6907,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3046 u124 124)⟩,⟨⟨Z908,(R (R Z4769 u8 8) u72 72),Z908,Z908⟩,⟨(R u93 Z1533 93),(R Z5801 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),(R Z7241 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3315 u124 124)⟩,⟨⟨Z1035,(R (R Z4844 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1837,(R Z6268 u44 44),Z1837,Z1837⟩,⟨(R Z2678 u124 124),Z7525,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3620⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3883,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1323,Z5313,Z1323,Z1323⟩,⟨(R u103 Z2061 103),Z6744,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2874,(R Z7814 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z556,Z4378,Z556,Z556⟩,⟨(R u12 Z1425 12),Z5549,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2334 45),(R Z7000 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z957,(R (R Z4787 u8 8) u72 72),Z957,Z957⟩,⟨(R u93 Z1581 93),Z5989,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),Z7278,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3359⟩,⟨⟨Z1091,(R (R Z4864 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1860,(R Z6400 u64 64),Z1860,Z1860⟩,⟨Z2750,Z7586,Z2750,Z2750⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨(R u24 Z1151 24),(R (R Z4897 u8 8) u72 72),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1945,(R Z6532 u64 64),Z1945,Z1945⟩,⟨Z2782,Z7691,Z2782,Z2782⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4030 u8 8) u72 72),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1356,Z5380,Z1356,Z1356⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z6832 u44 44),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨(R u60 Z2949 60),(R Z7845 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4531,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1473 29),Z5652,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2420 109),Z7093,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3211⟩,⟨⟨Z991,(R (R Z4811 u8 8) u72 72),Z991,Z991⟩,⟨Z1712,(R Z6100 u64 64),Z1712,Z1712⟩,⟨(R u49 Z2590 49),Z7358,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1198 u88 88),Z5238,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1973,Z6620,Z1973,Z1973⟩,⟨Z2820,(R Z7726 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u103 Z346 103),Z4215,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1389,Z5434,Z1389,Z1389⟩,⟨Z2273,(R Z6866 u44 44),Z2273,Z2273⟩,(R u60 Z3005 60)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4671 u106 106),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1501 29),Z5721,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2478,(R Z7166 u64 64),Z2478,Z2478⟩,Z3294⟩,⟨⟨(R u24 Z1007 24),(R (R Z4829 u8 8) u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6192,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u60 Z2648 60),Z7490,(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,Z5279,Z1254,Z1254⟩,⟨Z2041,Z6684,Z2041,Z2041⟩,⟨Z2846,(R Z7798 u44 44),Z2846,Z2846⟩⟩,⟨⟨Z512,Z4322,Z512,Z512⟩,⟨Z1411,Z5480,Z1411,Z1411⟩,⟨(R u109 Z2316 109),(R Z6931 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3050 u124 124)⟩,⟨⟨Z923,(R (R Z4773 u8 8) u72 72),Z923,Z923⟩,⟨Z1553,Z5812,Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z7252,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3320⟩,⟨⟨Z1039,(R (R Z4849 u8 8) u72 72),Z1039,Z1039⟩,⟨(R u99 Z1845 99),Z6284,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2705,(R Z7546 u44 44),Z2705,Z2705⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z3983 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1330,Z5318,Z1330,Z1330⟩,⟨Z2068,(R Z6763 u64 64),Z2068,Z2068⟩,⟨Z2887,(R Z7820 u44 44),Z2887,Z2887⟩⟩,⟨⟨(R Z560 u76 76),Z4406,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u12 Z1430 12),Z5557,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2358 109),(R Z7016 u44 44),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z962,(R (R (R Z4792 u8 8) u72 72) u106 106),Z962,Z962⟩,⟨(R u93 Z1591 93),(R Z6004 u44 44),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2550 113),Z7307,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3382⟩,⟨⟨(R u24 Z1108 24),(R (R Z4870 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1864,(R Z6424 u44 44),Z1864,Z1864⟩,⟨Z2763,(R Z7605 u44 44),Z2763,Z2763⟩,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34196 ok34196)
