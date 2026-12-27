import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s38191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 1062957271447371844) (lf 57349)) (node (lf 11068532865973856010252) (lf 1080973869248479248) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15973531790) (lf 1135024765922148438) (lf 15973531790) (lf 15973531790)) (node (lf 140203907735787) (lf 1062924286098538504) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1140924423) (lf 1135014318951071772) (lf 1140924423) (lf 1140924423)) (node (lf 12282388627) (lf 1135007172125491228) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 8855446073854818779212) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975162455) (lf 1153040261258608652) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1225023080250834952) (lf 123157517459552) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12819292335) (lf 1008916278968844360) (lf 12819292335) (lf 12819292335)) (node (lf 17248821469) (lf 1130531059885998102) (lf 17248821469) (lf 17248821469)) (node (lf 141304224686273) (lf 1062930883168305172) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1400995) (lf 918820090991050768) (lf 1400995) (lf 1400995)) (node (lf 44535120437257) (lf 9371954890327439704108) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 1130538761970434152) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 8560181053094384680996) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335443) (lf 107214061027344) (lf 1098987168514834502) (lf 1335443)) (node (lf 8707655931444491223180) (lf 1144046255204073488) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553901350691461164236816) (lf 963880283634581576) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9372026984762366017710) (lf 1153055654153191432) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 13624254603) (lf 123156577935456) (lf 13624254603) (lf 13624254603)) (node (lf 135801968418983) (lf 9298077833243826683932) (lf 135801968418983) (lf 135801968418983)) (node (lf 729161) (lf 1130485978969063432) (lf 729161) (lf 729161)) (node (lf 7986913369) (lf 9002749776382260445198) (lf 7986913369) (lf 7986913369))) (node (node (lf 12147990677) (lf 131954281152547) (lf 12147990677) (lf 12147990677)) (node (lf 1614019) (lf 1144052855092527228) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1130538757541249062) (lf 1990891) (lf 1990891)) (node (lf 3416479) (lf 1153011674626949142) (lf 3416479) (lf 3416479))) (node (node (lf 8412526040113556504708) (lf 138549740404752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107668906181) (lf 1135007173333450798) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110232232) (lf 7969624018563054534664) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3440973) (lf 9076770951952484466724) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074084997) (lf 123158389325840) (lf 140751984590928) (lf 11074084997)) (node (lf 131403519221927) (lf 819749700650762268) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443482329) (lf 918844288031883336) (lf 16443482329) (lf 16443482329)) (node (lf 132507057856689) (lf 7969732107153134878732) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 112711552835723) (lf 1135001675037114412) (lf 112711552835723) (lf 112711552835723)) (node (lf 94905178124558540946620442) (lf 1008900885806055468) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 138000521592844) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 9076770939857856561166) (lf 2072701) (lf 2072701))) (node (node (lf 729111) (lf 1144024269602144328) (lf 729111) (lf 729111)) (node (lf 15369609413) (lf 1135006073687605292) (lf 15369609413) (lf 15369609413)) (node (lf 6778560549) (lf 1130533261996294212) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 9076861016248450646038) (lf 3490065) (lf 3490065))) (node (node (lf 8486322021408760414342) (lf 918829986595848208) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980235) (lf 9298122879135705120814) (lf 13758980235) (lf 13758980235)) (node (lf 68726792429613) (lf 7305586267904576503816) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375457) (lf 9076861025044543668262) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764852231) (lf 105563585798172) (lf 9076897081329353392216) (lf 4764852231)) (node (lf 132503030849705) (lf 9371729701549977747484) (lf 132503030849705) (lf 132503030849705)) (node (lf 65426915254343) (lf 1135030264285593696) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 8560172032700990390284) (lf 2007157) (lf 2007157))) (node (node (lf 9961448974183116652550) (lf 112162266251331) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12953559213) (lf 12886393000) (lf 12953559213) (lf 12953559213)) (node (lf 1810589) (lf 1130511268542185492) (lf 1810589) (lf 1810589)) (node (lf 14093884496544902529118) (lf 8560027921910960783380) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 990895282651824268) (lf 1135030259721961507) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14430036103) (lf 1144019870012129324) (lf 14430036103) (lf 14430036103)) (node (lf 7449927751) (lf 138003205521488) (lf 7449927751) (lf 7449927751)) (node (lf 3227943) (lf 96768029753380) (lf 3227943) (lf 3227943))) (node (node (lf 1044931881915957384) (lf 112162400469008) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130306960629957) (lf 123158188687456) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 1071953477465128968) (lf 139104127590605) (lf 139104127590605)) (node (lf 3244399) (lf 1062968271127281752) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 8560262135479863541828) (lf 1106053)) (node (lf 95119232770189) (lf 1008918473160097808) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388905489) (lf 1144037462735044704) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194343) (lf 8560262102494514708488) (lf 16175194343) (lf 16175194343))) (node (node (lf 110512261111943) (lf 1144021518205829148) (lf 110512261111943) (lf 110512261111943)) (node (lf 99517816152213) (lf 963875883843239964) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270018969750) (lf 9372026965513663807564) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 135805995245751) (lf 6051198666989325418510) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12013707411) (lf 139651064447102) (lf 12013707411) (lf 12013707411)) (node (lf 17114325167) (lf 963882481718313036) (lf 17114325167) (lf 17114325167)) (node (lf 876645) (lf 138000521789476) (lf 876645) (lf 876645)) (node (lf 1157564759124345024) (lf 9003056024455457079316) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 10773348923200854310916) (lf 1134992876326060048) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333810761) (lf 100067639148590) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282160193960349040712) (lf 1130538762238869612) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3342661) (lf 1153030367264423972) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 12885188624) (lf 8707836089169320017990) (lf 872488965)) (node (lf 1433647) (lf 98967322066972) (lf 1433647) (lf 1433647)) (node (lf 1761491) (lf 1008918478931624012) (lf 1761491) (lf 1761491)) (node (lf 62129856913489) (lf 7969633027961332547596) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 909820592747806859) (lf 138549740724348) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 855784546461073558) (lf 9298122869240100470812) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272265) (lf 1130512367248523272) (lf 15101272265) (lf 15101272265)) (node (lf 974937) (lf 972874286065451022) (lf 974937) (lf 974937))) (node (node (lf 5838659603) (lf 138551351017539) (lf 5838659603) (lf 5838659603)) (node (lf 1613893) (lf 7527055302971760164908) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 16845766736) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 140749300744214) (lf 3178761) (lf 3178761))) (node (node (lf 1324114368157466630) (lf 100067101212688) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1044953874296258756) (lf 963875885051199534) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726091) (lf 7969633025762309292040) (lf 15906726091) (lf 15906726091)) (node (lf 3211601) (lf 9076843009546522525732) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221601413) (lf 138546787147792) (lf 140753058463824) (lf 13221601413)) (node (lf 131403384971407) (lf 8264916049926136627228) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443449493) (lf 1135017070146060360) (lf 16443449493) (lf 16443449493)) (node (lf 1085498367919587504) (lf 9076536751577721241612) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 112711552966797) (lf 105564794544174) (lf 112711552966797) (lf 112711552966797)) (node (lf 2056381) (lf 105564794585134) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 1130531059214909452) (lf 1810525) (lf 1810525)) (node (lf 14020088513050138345532) (lf 6051207677487115059220) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 729097) (lf 1080976071694614604) (lf 729097) (lf 729097)) (node (lf 1630279) (lf 918834391085056044) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 140750642249755) (lf 15638241445) (lf 15638241445)) (node (lf 3375389) (lf 792724804888477732) (lf 3375389) (lf 3375389))) (node (node (lf 128104447402149) (lf 1135002771930857488) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 9371954891426951331886) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 1153003977105915912) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490145) (lf 1044942877501489220) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9597689991) (lf 918823944650850332) (lf 9076861061328427384936) (lf 9597689991)) (node (lf 132504104607917) (lf 918833290499686428) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038939215151174) (lf 1144052856703139964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662517) (lf 8560181039900245147660) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745222795) (lf 123157382692931) (lf 11745222795) (lf 11745222795)) (node (lf 12685058205) (lf 123157517500512) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 1130531059751780372) (lf 6510338135) (lf 6510338135)) (node (lf 115457101795695841518534718) (lf 96766956011540) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12751913102) (lf 1144037459110920259) (lf 12751913102) (lf 12751913102)) (node (lf 44535120453701) (lf 9371846803936382615596) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 138005084799056) (lf 6912794663) (lf 6912794663)) (node (lf 3391789) (lf 1071953479344177188) (lf 3391789) (lf 3391789))) (node (node (lf 11745468587) (lf 138550679928848) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472097464516) (lf 918844287226576968) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368016167116) (lf 7969876220142187741192) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3375473) (lf 1071984266475061352) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1153040265016705092) (lf 1597573)) (node (lf 130304007577765) (lf 1008923970718318608) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192777) (lf 109964049170504) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194287) (lf 1153040260990173192) (lf 16175194287) (lf 16175194287))) (node (node (lf 900812293645844612) (lf 12886278307) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702322458773) (lf 7527172387765978988572) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 9298239994716249522262) (lf 6510288983) (lf 6510288983)) (node (lf 135805189939383) (lf 792723703900438542) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1220629) (lf 112163072270412) (lf 1220629) (lf 1220629)) (node (lf 12953559217) (lf 1144026466813460556) (lf 12953559217) (lf 12953559217)) (node (lf 1925349) (lf 138000521805862) (lf 1925349) (lf 1925349)) (node (lf 1157563658807279808) (lf 792723704437309462) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 125905692598437) (lf 12080971792) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135164195684672269221896) (lf 1008905284255219758) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388489) (lf 140754334629998) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293511) (lf 1071946878650286116) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 109955995164688) (lf 9076861042636729712710) (lf 1409392645)) (node (lf 11142328842320922066958) (lf 918826693429919772) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430134419) (lf 1080981570527821910) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792527921232) (lf 6051207673089068548108) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 24740957921293) (lf 105564660326444) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107989974220062870) (lf 9371954881531346681884) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761931) (lf 1130533257969762312) (lf 761931) (lf 761931)) (node (lf 860249) (lf 7969885230639977381902) (lf 860249) (lf 860249))) (node (node (lf 14429642887) (lf 139651064529022) (lf 14429642887) (lf 14429642887)) (node (lf 11953940559313576148996) (lf 9297942734051098345516) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852597349) (lf 138004682637422) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 891795194960723990) (lf 3195149) (lf 3195149))) (node (node (lf 127005338443943) (lf 963864884028997648) (lf 127005338443943) (lf 127005338443943)) (node (lf 1044953874296258696) (lf 1144019870146347054) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15772246187) (lf 7305577260705321746440) (lf 15772246187) (lf 15772246187)) (node (lf 3408215) (lf 1062946280223637542) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7231862348606289805445) (lf 92369916755996) (lf 140753326932048) (lf 7231862348606289805445)) (node (lf 8781442908838841073806) (lf 810743600907665436) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443285653) (lf 1080976073640771660) (lf 16443285653) (lf 16443285653)) (node (lf 7986913395) (lf 972874285931233292) (lf 7986913395) (lf 7986913395))) (node (node (lf 918828892453707914) (lf 963865983540813870) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1466539) (lf 1135002774884286510) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 140754333827084) (lf 8389369933) (lf 8389369933)) (node (lf 141304224653533) (lf 8559964871516177481748) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10478020865789331144716) (lf 1135019269370642508) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 98531217821732469624815622) (lf 1135007173199233068) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 138001997496390) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 7969741127546529169444) (lf 3522845) (lf 3522845))) (node (node (lf 97318121808009) (lf 112162266251280) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114947140) (lf 112162401321036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639725) (lf 7305658325498614562824) (lf 139104127639725) (lf 139104127639725)) (node (lf 3228003) (lf 1062958375522631750) (lf 3228003) (lf 3228003)))) (node (node (node (lf 10134610055) (lf 1008895937198424092) (lf 9076897092324469669996) (lf 10134610055)) (node (lf 1080969475564880044) (lf 1135006072613863452) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 119311441748167) (lf 9371864833728054919240) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443547829) (lf 1062926485121794060) (lf 16443547829) (lf 16443547829))) (node (node (lf 1433743) (lf 139650057355299) (lf 1433743) (lf 1433743)) (node (lf 16980091037) (lf 109964049055816) (lf 16980091037) (lf 16980091037)) (node (lf 12986944728738600517712) (lf 140754333892628) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443678910) (lf 7305793440084505690132) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 15101075613) (lf 1144052856904466556) (lf 15101075613) (lf 15101075613)) (node (lf 48933703852103) (lf 9298077842039919706156) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 1130533263338471512) (lf 15638257831) (lf 15638257831)) (node (lf 3408175) (lf 7305793448880598712356) (lf 3408175) (lf 3408175))) (node (node (lf 15772016811) (lf 117660629778448) (lf 15772016811) (lf 15772016811)) (node (lf 1062970472097415308) (lf 1144024268595511368) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298226494919463764140) (lf 891787498379329544) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3539313) (lf 140753461706862) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1597575) (lf 85766403489808) (lf 1153051260133146692) (lf 1597575)) (node (lf 130303739076749) (lf 1080987063388209168) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473473078755400) (lf 131954281726064) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 17114718439) (lf 1153049057083326472) (lf 17114718439) (lf 17114718439))) (node (node (lf 1138699) (lf 112161461657676) (lf 1138699) (lf 1138699)) (node (lf 1098977826827436180) (lf 9371846795140289593372) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729175) (lf 9372026976508780085344) (lf 729175) (lf 729175)) (node (lf 1112522164304265398) (lf 7969732108252646506510) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10537312403) (lf 117660629778499) (lf 10537312403) (lf 10537312403)) (node (lf 565315) (lf 1080987067146436704) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1130531060959739942) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 7969732112650693017622) (lf 3219847) (lf 3219847))) (node (node (lf 125906229502117) (lf 112161460944912) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514274869385) (lf 105565331505198) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461640) (lf 5239505895649074839560) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162443) (lf 8560262117887677497380) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 117653516083216) (lf 1062968266563715152) (lf 4630683653)) (node (lf 97318524510375) (lf 1134999475544096796) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564352149) (lf 1135030263614505056) (lf 14564352149) (lf 14564352149)) (node (lf 141303419363561) (lf 792723703766220812) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 42334217805837) (lf 918841537910636588) (lf 42334217805837) (lf 42334217805837)) (node (lf 1007677) (lf 105564660367404) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 140754333794312) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072827) (lf 1062927584633421838) (lf 2072827) (lf 2072827))) (node (node (lf 188437) (lf 1008916280780783688) (lf 188437) (lf 188437)) (node (lf 112713432342661) (lf 918833291573428268) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 1130512371275055172) (lf 7315693637) (lf 7315693637)) (node (lf 3244303) (lf 1107967979624726550) (lf 3244303) (lf 3244303))) (node (node (lf 127005875364007) (lf 1144008871808172048) (lf 127005875364007) (lf 127005875364007)) (node (lf 5167996939) (lf 9298077843139431333934) (lf 5167996939) (lf 5167996939)) (node (lf 62129722662989) (lf 1153002877594271752) (lf 62129722662989) (lf 62129722662989)) (node (lf 3391835) (lf 1062940778772955174) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617319431) (lf 878297595318222876) (lf 9003056061838852423768) (lf 2617319431)) (node (lf 97318524526761) (lf 7895990175650529263644) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098997070428668052) (lf 1080981571198910550) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16577880275) (lf 1107982274752593932) (lf 16577880275) (lf 16577880275))) (node (node (lf 25839664226315) (lf 1144021519413788718) (lf 25839664226315) (lf 25839664226315)) (node (lf 4094009373) (lf 112162267005004) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 140754333843470) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345000124) (lf 7231862348601457147924) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10537312397) (lf 1080981571400237142) (lf 10537312397) (lf 10537312397)) (node (lf 13490512007) (lf 963875884916981804) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 1130534361642156102) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 9076545771971115532324) (lf 3309861) (lf 3309861))) (node (node (lf 792726454291169416) (lf 138550545711120) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100344827939107644646129676) (lf 139650192015486) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823917) (lf 891809492369981448) (lf 132507057823917) (lf 132507057823917)) (node (lf 3309929) (lf 129754184122448) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355901063) (lf 1080949679992627228) (lf 13355901063) (lf 13355901063)) (node (lf 1378164161560985618) (lf 918834390011314204) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 135804250415255) (lf 8265105227498765598796) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986896983) (lf 8560262104693537964044) (lf 7986896983) (lf 7986896983))) (node (node (lf 44531361882121) (lf 12886392899) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953575607) (lf 131954281611376) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457315920) (lf 1130511268676403222) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358904033) (lf 8560181044298291658772) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 352291) (lf 98966515712016) (lf 352291) (lf 352291)) (node (lf 48933166964745) (lf 9298122878036193493036) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 140754334449752) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 9076680879959936892964) (lf 3391803) (lf 3391803))) (node (node (lf 11068316684945203691532) (lf 139650862661648) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16040648847) (lf 1135019268364009548) (lf 16040648847) (lf 16040648847)) (node (lf 69826438324271) (lf 9002902895471056437256) (lf 69826438324271) (lf 69826438324271)) (node (lf 3449251) (lf 8560181070686570725444) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 1098986069003206724) (lf 90117)) (node (lf 97318390292645) (lf 1135017065582231568) (lf 97318390292645) (lf 97318390292645)) (node (lf 130855441318030) (lf 1144031965176905814) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194347) (lf 1098953083654373384) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140924421) (lf 1144000075715076124) (lf 1140924421) (lf 1140924421)) (node (lf 16308953267) (lf 1144014371380248604) (lf 16308953267) (lf 16308953267)) (node (lf 1108004270019068102) (lf 9298167931624653324364) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 13798732086116386390102) (lf 9076861010750892507148) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1543675923) (lf 123158390030432) (lf 1543675923) (lf 1543675923)) (node (lf 1564855) (lf 1080973873006903368) (lf 1564855) (lf 1564855)) (node (lf 17248821465) (lf 1130537656955863062) (lf 17248821465) (lf 17248821465)) (node (lf 141304224555201) (lf 140747421122580) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1466531) (lf 963856087935844368) (lf 1466531) (lf 1466531)) (node (lf 57730333745221) (lf 9298239971626505338924) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161893) (lf 140754334580840) (lf 7584161893) (lf 7584161893)) (node (lf 3195205) (lf 8781541981979301953572) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 12080930832) (lf 1107994367903793222) (lf 1597587)) (node (lf 8707709976289488486540) (lf 1144052852273938448) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 1008916279908368456) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 1153056753664835592) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 123158389915744) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418967) (lf 9371864809538799108124) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101272279) (lf 1130494775062216712) (lf 15101272279) (lf 15101272279)) (node (lf 974965) (lf 9076536752677232869390) (lf 974965) (lf 974965))) (node (node (lf 12147925125) (lf 131954281570416) (lf 12147925125) (lf 12147925125)) (node (lf 1630403) (lf 810743601981407276) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 140754334040102) (lf 1925315) (lf 1925315)) (node (lf 3449251) (lf 7305658333195195957270) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 139649252048912) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 1144014372588208174) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992018976014504) (lf 8559919828922833928200) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3457357) (lf 1153040262869221412) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221568645) (lf 131948912074768) (lf 1062977062656868432) (lf 13221568645)) (node (lf 131403519221903) (lf 864785696924467228) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832836757) (lf 963880284305670216) (lf 14832836757) (lf 14832836757)) (node (lf 141303419347121) (lf 8560027917512914272268) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 95118293049477) (lf 1135014320024813612) (lf 95118293049477) (lf 95118293049477)) (node (lf 1564861) (lf 1144008874627416108) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 1130511268005314572) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347548) (lf 1153040261392826382) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 172041) (lf 963882476215304259) (lf 172041) (lf 172041)) (node (lf 13758931077) (lf 1144013272942362668) (lf 13758931077) (lf 13758931077)) (node (lf 15906709733) (lf 1130534361507938372) (lf 15906709733) (lf 15906709733)) (node (lf 3522833) (lf 1153052356557783062) (lf 3522833) (lf 3522833))) (node (node (lf 8486322024707295297670) (lf 963865983540641808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1925323) (lf 9371909855430677545006) (lf 1925323) (lf 1925323)) (node (lf 59930162339885) (lf 675614716265152520) (lf 59930162339885) (lf 59930162339885)) (node (lf 3408225) (lf 891820490170613828) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617434119) (lf 107215269888028) (lf 1153056759033544792) (lf 2617434119)) (node (lf 132504104607919) (lf 100067639001116) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106488855) (lf 1144037463540351072) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566579) (lf 1153029266142167052) (lf 8389566579) (lf 8389566579))) (node (node (lf 1215997189231337482) (lf 112163273736268) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 12953559197) (lf 109963377967176) (lf 12953559197) (lf 12953559197)) (node (lf 16980353229) (lf 1130512368053829652) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529086) (lf 8560036929110215540756) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1237135) (lf 1135030262339436640) (lf 1237135) (lf 1237135)) (node (lf 15503777927) (lf 7527172396562072010796) (lf 15503777927) (lf 15503777927)) (node (lf 7449927719) (lf 138004279394384) (lf 7449927719) (lf 7449927719)) (node (lf 3309863) (lf 972874287541846052) (lf 3309863) (lf 3309863))) (node (node (lf 1044931881915941000) (lf 117659958689808) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 121509793800333) (lf 131954281709680) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590573) (lf 140749300629512) (lf 139104127590573) (lf 139104127590573)) (node (lf 3285391) (lf 1071975470382039128) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 8707836088069808390212) (lf 1138821)) (node (lf 130303739125925) (lf 1080976068271767568) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192781) (lf 1135039059573309552) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 8707836055084459556872) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 110512261111941) (lf 94569275613228) (lf 110512261111941) (lf 110512261111941)) (node (lf 134702322573461) (lf 1080969474155085852) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108003719927611542) (lf 9372081008709192351820) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310323415) (lf 792714907807285262) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12013723795) (lf 109964049014856) (lf 12013723795) (lf 12013723795)) (node (lf 2089151) (lf 1008918477992099916) (lf 2089151) (lf 2089151)) (node (lf 827427) (lf 1130531060825522212) (lf 827427) (lf 827427)) (node (lf 1157564759124213952) (lf 1153049057888632852) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1315106069256880132) (lf 1144000075715018768) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 48933703852041) (lf 105565197287470) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789404873) (lf 140754334613612) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162439) (lf 972867685371740196) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 12886237200) (lf 1153040265150922822) (lf 1409359877)) (node (lf 61026049777679) (lf 100066833694748) (lf 61026049777679) (lf 61026049777679)) (node (lf 1990867) (lf 1080976072969683020) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 6051198665889813790732) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1155085) (lf 138551552704636) (lf 1155085) (lf 1155085)) (node (lf 1107989974220161190) (lf 9371909845535072895004) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123159866687688) (lf 137997836746760) (lf 123159866687688) (lf 123159866687688)) (node (lf 7852597337) (lf 1071953477867782158) (lf 7852597337) (lf 7852597337))) (node (node (lf 12282159251) (lf 138551552901244) (lf 12282159251) (lf 12282159251)) (node (lf 11953940561512800755778) (lf 7895990184446622285868) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 8929278100447367282850) (lf 138003206242392) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 882787995705966614) (lf 3211529) (lf 3211529))) (node (node (lf 10847144907794593103878) (lf 105564659351568) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 972888033719779464) (lf 1008911881324986414) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726059) (lf 1152999579059339272) (lf 15906726059) (lf 15906726059)) (node (lf 3244369) (lf 9076861023945032040484) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074183301) (lf 138551552344080) (lf 1071986461069115472) (lf 11074183301)) (node (lf 131403384938639) (lf 8855211860285916020764) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443482309) (lf 1144024269400817736) (lf 16443482309) (lf 16443482309)) (node (lf 1153054011731837104) (lf 8707610877302113878028) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 774704907278172292) (lf 105564793757742) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1564851) (lf 900815594260594734) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 1130533258238197772) (lf 6510321741) (lf 6510321741)) (node (lf 114852565098911132447113276) (lf 792716007721582612) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1261056275651919880) (lf 1080976068271767619) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12027736550504451858498) (lf 963870387358842924) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443613413) (lf 140750642700356) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 7231871364596804927524) (lf 3391773) (lf 3391773))) (node (node (lf 97318121824393) (lf 1144009971319816208) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388872717) (lf 9298239972726016966702) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 792723703497785352) (lf 132507057873101) (lf 132507057873101)) (node (lf 3514795) (lf 140750643134532) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 918820090991370268) (lf 1153055660595642472) (lf 10134560903)) (node (lf 132504104607913) (lf 963869286773473308) (lf 132504104607913) (lf 132504104607913)) (node (lf 103366625961301253300994070) (lf 7896125307828606435400) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549861) (lf 1153030365653811212) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745222791) (lf 123158390014048) (lf 11745222791) (lf 11745222791)) (node (lf 16980091061) (lf 131953610522736) (lf 16980091061) (lf 16980091061)) (node (lf 8523620447) (lf 1130533258775068692) (lf 8523620447) (lf 8523620447)) (node (lf 141304358953199) (lf 972874286468104212) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1581213) (lf 1135039055815114819) (lf 1581213) (lf 1581213)) (node (lf 48933166964805) (lf 7896125292435443646508) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 138005219033168) (lf 16040927463) (lf 16040927463)) (node (lf 3457325) (lf 1098975077108449316) (lf 3457325) (lf 3457325))) (node (node (lf 11611234443) (lf 139650191573008) (lf 11611234443) (lf 11611234443)) (node (lf 990904631520952460) (lf 1008916279774150728) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007368016167084) (lf 8560172030501967134728) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3408241) (lf 1108013063494090856) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 9003056050843736145988) (lf 1138823)) (node (lf 103915728511117) (lf 1080981565829988368) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750363153) (lf 112163072426060) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718443) (lf 8707908112678497615880) (lf 17114718443) (lf 17114718443))) (node (node (lf 900812293645844612) (lf 109962438402120) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 846776247694688404) (lf 7896107269240841109532) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510288983) (lf 9372026971011221946454) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280365782) (lf 7231862345302922264590) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1946329107) (lf 112163071557699) (lf 1946329107) (lf 1946329107)) (node (lf 17248559293) (lf 1008923975550238806) (lf 17248559293) (lf 17248559293)) (node (lf 1990885) (lf 1130511269750145062) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 7231862349700968775702) (lf 3162371) (lf 3162371))) (node (node (lf 99517145063557) (lf 12215189520) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485861384) (lf 1080962878293278766) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388457) (lf 1130538762775740532) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342663) (lf 1098968476817162276) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 109964249595920) (lf 1153051260267364422) (lf 2483134469)) (node (lf 11142328850567594852366) (lf 963862689703706652) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309182611) (lf 1135024766056366166) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107241) (lf 792716007184711692) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 42333143965709) (lf 107215270019116) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653868811560468630) (lf 9298239962830412316700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007709) (lf 1130534357481406472) (lf 1007709) (lf 1007709)) (node (lf 1693418338862825560) (lf 8560181040999756775438) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 14429905047) (lf 918844288233209928) (lf 14429905047) (lf 14429905047)) (node (lf 11953940561512599404548) (lf 9371729710346070769708) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258181) (lf 138005085290612) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 1153030366324899862) (lf 3244301) (lf 3244301))) (node (node (lf 100616656707719) (lf 1008900880973791248) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044953874296242312) (lf 7896107279136445759534) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9224444023324234301610) (lf 666607517010395144) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424599) (lf 140749300875302) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1105927) (lf 774708756574732316) (lf 140753998102608) (lf 1105927)) (node (lf 8781505959783715651726) (lf 819750800162406428) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098999269854691524) (lf 1135019269169315916) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16577896691) (lf 1062946278478807052) (lf 16577896691) (lf 16577896691))) (node (node (lf 7527046286980775231620) (lf 1008901984982138926) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 2056371) (lf 12215287976) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 1130511268139532302) (lf 6241755165) (lf 6241755165)) (node (lf 141304224653501) (lf 1153003977911222292) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10478164980977407000588) (lf 1144026463994478659) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12027736550504384708614) (lf 1144014372453990444) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547813) (lf 1130522267014070342) (lf 16443547813) (lf 16443547813)) (node (lf 3178789) (lf 8560036937906308562980) (lf 3178789) (lf 3178789))) (node (node (lf 128104984289445) (lf 117659824472080) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344237589254090412032012) (lf 117659959459926) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 7969741112153366380552) (lf 130307900154029) (lf 130307900154029)) (node (lf 3260771) (lf 140750777352262) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11208351879) (lf 1008892084880957468) (lf 1153056760375722092) (lf 11208351879)) (node (lf 1080969475564880040) (lf 1144013271868620828) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 119311441748119) (lf 8855401035659521736776) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513980596) (lf 1098955282677628940) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9346855575561) (lf 139650057355331) (lf 9346855575561) (lf 9346855575561)) (node (lf 9298023808193998979228) (lf 112163072311372) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 12986944728738600517712) (lf 1130494776001740822) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304359002353) (lf 8560172037099036901396) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15033958556) (lf 92369445945360) (lf 15033958556) (lf 15033958556)) (node (lf 57729796874311) (lf 9371864818334892130348) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 1130534362850115672) (lf 16577847527) (lf 16577847527)) (node (lf 3457327) (lf 882795692287361060) (lf 3457327) (lf 3457327))) (node (node (lf 8633859947400709554314) (lf 123158187999248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040681671) (lf 963882482523619404) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007367613317292) (lf 7969885227341442498568) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3252619) (lf 140753998577782) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 107212852920336) (lf 972886377069412422) (lf 1204363)) (node (lf 130304812884109) (lf 1135030259721961488) (lf 130304812884109) (lf 130304812884109)) (node (lf 12396644407632368042000) (lf 138551351492732) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 140203773452463) (lf 9076861008551869251592) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1006739467) (lf 112161460944963) (lf 1006739467) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 7896125283639350624284) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288969) (lf 9372081019704308629600) (lf 6510288969) (lf 6510288969)) (node (lf 1144050110474928310) (lf 8560027918612425900046) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12147925139) (lf 123158188548192) (lf 12147925139) (lf 12147925139)) (node (lf 581699) (lf 1135030262674980960) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1130533259983028262) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 8560027923010472411158) (lf 3227907) (lf 3227907))) (node (node (lf 125906229436549) (lf 117659019165712) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107668906183) (lf 918834391219273774) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110461608) (lf 792710509358055432) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3244363) (lf 8707836070477622345764) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 117660831105040) (lf 1071975465952673872) (lf 4630814725)) (node (lf 131403519221931) (lf 1144006674798854172) (lf 131403519221931) (lf 131403519221931)) (node (lf 16443400389) (lf 1144037462869262432) (lf 16443400389) (lf 16443400389)) (node (lf 132507192074417) (lf 7231862344203410636812) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 81000833945388945089052676) (lf 1008900885470511148) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 516139) (lf 900814494748966956) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 1130484879725854732) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 140747018469390) (lf 2089211) (lf 2089211))) (node (node (lf 5972877333) (lf 1080973874818842696) (lf 5972877333) (lf 5972877333)) (node (lf 15369576645) (lf 963869287847215148) (lf 15369576645) (lf 15369576645)) (node (lf 7315693605) (lf 138001863278660) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 140747555340310) (lf 3375377) (lf 3375377))) (node (node (lf 6715398561535624495238) (lf 98967723819024) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328511995280900106) (lf 9371864819434403758126) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68727060930637) (lf 6051207670890045292552) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440987) (lf 140748629082150) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4764803079) (lf 98966516031516) (lf 1153049062452035672) (lf 4764803079)) (node (lf 106114751783085) (lf 8264925057125391384604) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098999269451923604) (lf 1135024766727454806) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577880243) (lf 140749300662284) (lf 16577880243) (lf 16577880243))) (node (node (lf 25839664226311) (lf 12886376611) (lf 25839664226311) (lf 25839664226311)) (node (lf 8389107757) (lf 117659825143894) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 1130485979774369812) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513899808129212) (lf 7305649324896429572116) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14832345237) (lf 1135024762163740739) (lf 14832345237) (lf 14832345237)) (node (lf 127008023060679) (lf 1008911881190768684) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 1130537660177088582) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 1153012775078117412) (lf 3326245) (lf 3326245))) (node (node (lf 1044931881915957412) (lf 139650057355280) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100344827939109294114897932) (lf 109964049154120) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091597) (lf 96766150705160) (lf 139104396091597) (lf 139104396091597)) (node (lf 3178861) (lf 130853695766608) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13356032135) (lf 1080971123422527516) (lf 13356032135) (lf 13356032135)) (node (lf 12282405043) (lf 963870386285101084) (lf 12282405043) (lf 12282405043)) (node (lf 135804116164807) (lf 8855401037858544992332) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523800663) (lf 8707836057283482812428) (lf 8523800663) (lf 8523800663))) (node (node (lf 1224988445433233416) (lf 109964250497096) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12953575599) (lf 138551351378044) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401323098192) (lf 1130512368188047382) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304358904001) (lf 1153030366190682132) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 417827) (lf 100066027339792) (lf 417827) (lf 417827)) (node (lf 57729259986953) (lf 9371909854331165917228) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 1130533264412213352) (lf 16577781927) (lf 16577781927)) (node (lf 3522875) (lf 1153029267752779812) (lf 3522875) (lf 3522875))) (node (node (lf 11068532865973856059428) (lf 918844280247222288) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15973564614) (lf 1144026467618766924) (lf 15973564614) (lf 15973564614)) (node (lf 13503584177088541573222) (lf 1153030365385375752) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3187075) (lf 1153030369411907652) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90119) (lf 3473789) (lf 1107993268392165444) (lf 90119)) (node (lf 97318390292621) (lf 1144024264971190288) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 1080987067951743072) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090799) (lf 1107960283043332104) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 4899086345) (lf 1144003926019784732) (lf 4899086345) (lf 4899086345)) (node (lf 16308920467) (lf 900825489059938332) (lf 16308920467) (lf 16308920467)) (node (lf 972895731106496662) (lf 9371954907919625748556) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 140204310421719) (lf 1153051256375050252) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3422724115) (lf 138550679928899) (lf 3422724115) (lf 3422724115)) (node (lf 17114325175) (lf 1135017068535447624) (lf 17114325175) (lf 17114325175)) (node (lf 140752589652184) (lf 1130538756467507222) (lf 140752589652184) (lf 140752589652184)) (node (lf 141303419248833) (lf 8560262109091584475156) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1351717) (lf 1008892084880637968) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 9372026947921477763116) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258185) (lf 1130534364192292972) (lf 7047258185) (lf 7047258185)) (node (lf 3227973) (lf 9002902910864219226148) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 12215148560) (lf 140750776565830) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 774711505353801756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151123) (lf 1144024268729729096) (lf 5839151123) (lf 5839151123)) (node (lf 62129856946281) (lf 6051171644292049518604) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624270987) (lf 131952670957680) (lf 13624270987) (lf 13624270987)) (node (lf 135802505322663) (lf 8265105201110486532124) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384969) (lf 138000521560072) (lf 14564384969) (lf 14564384969)) (node (lf 7986815065) (lf 1153011674090078222) (lf 7986815065) (lf 7986815065))) (node (node (lf 810733704834072708) (lf 131954281152579) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1663171) (lf 819750801236148268) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 138001864065092) (lf 1925283) (lf 1925283)) (node (lf 3482023) (lf 891809493309505558) (lf 3482023) (lf 3482023))) (node (node (lf 1324083581831888902) (lf 783720896249823248) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 128106595131529) (lf 900825490267897902) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 1152998479547695112) (lf 7449976939) (lf 7449976939)) (node (lf 3490125) (lf 8707908128071660404772) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000375941) (lf 131954482479120) (lf 1099005860212703312) (lf 10000375941)) (node (lf 96218744414351) (lf 7527046286976412385308) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443449541) (lf 1008916280579457096) (lf 16443449541) (lf 16443449541)) (node (lf 141303419314353) (lf 8781388846397831544844) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 112710479093893) (lf 1144021519279570988) (lf 112710479093893) (lf 112710479093893)) (node (lf 1548467) (lf 98967724818478) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1130512367516958732) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347516) (lf 8707908115977032499214) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972860937) (lf 963882483530252364) (lf 5972860937) (lf 5972860937)) (node (lf 15369543813) (lf 105565331488812) (lf 15369543813) (lf 15369543813)) (node (lf 16443580645) (lf 1130537660042870852) (lf 16443580645) (lf 16443580645)) (node (lf 3408153) (lf 1153055655092715542) (lf 3408153) (lf 3408153))) (node (node (lf 97318121824421) (lf 1008901980485435408) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663115) (lf 8855446057362144362542) (lf 1663115) (lf 1663115)) (node (lf 68726792233005) (lf 7969669054559328321544) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440993) (lf 107763951337540) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4764917767) (lf 900805692213452828) (lf 8781713156148537688168) (lf 4764917767)) (node (lf 106114751766697) (lf 105565197139996) (lf 106114751766697) (lf 106114751766697)) (node (lf 65426915254295) (lf 1135039060378615920) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549875) (lf 891789697402585100) (lf 16980549875) (lf 16980549875))) (node (node (lf 1215997189231337478) (lf 117659824472131) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 16980123837) (lf 112162401222732) (lf 16980123837) (lf 16980123837)) (node (lf 14832738461) (lf 137998642053140) (lf 14832738461) (lf 14832738461)) (node (lf 14093884496544902398014) (lf 882802293920530452) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1564823) (lf 1135030259721961539) (lf 1564823) (lf 1564823)) (node (lf 8486466154191170060422) (lf 7896107278036934131756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 138004547862608) (lf 7986798663) (lf 7986798663)) (node (lf 3326247) (lf 1044931881579905060) (lf 3326247) (lf 3326247))) (node (node (lf 1400875) (lf 123157516910608) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 138551351476348) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 7305793433487435923464) (lf 130307497500845) (lf 130307497500845)) (node (lf 3309935) (lf 1108004267401068632) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 9002983993249698086980) (lf 1204357)) (node (lf 130303739125901) (lf 1135019264605519888) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750395921) (lf 1144046258828066928) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114734831) (lf 8781623031379431981064) (lf 17114734831) (lf 17114734831))) (node (node (lf 92368171745412) (lf 95668787241006) (lf 92368171745412) (lf 92368171745412)) (node (lf 103915996881045) (lf 1135012669683630108) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 8855446079352376918102) (lf 1777753) (lf 1777753)) (node (lf 140204310323383) (lf 6051207674188580175886) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14161207443) (lf 109964048269379) (lf 14161207443) (lf 14161207443)) (node (lf 12953575601) (lf 1080976072030158924) (lf 12953575601) (lf 12953575601)) (node (lf 106994141370981130044981282) (lf 1130533259848810532) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9482770506746634698944) (lf 9076861015148939018260) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 99517413531813) (lf 94569274638352) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874249) (lf 918833291707645998) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 1130537662861443182) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211591) (lf 1044925280483409956) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 12885450768) (lf 9003056051943247773766) (lf 2483101701)) (node (lf 11142112669538808283150) (lf 105564391833628) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1728659) (lf 1135019268498227276) (lf 1728659) (lf 1728659)) (node (lf 1657386792662171728) (lf 792714907673067532) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 15944059559947) (lf 139651064332414) (lf 15944059559947) (lf 15944059559947)) (node (lf 1107989974220161174) (lf 8855446047466539712540) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778333) (lf 1130522262853320712) (lf 778333) (lf 778333)) (node (lf 958569) (lf 140749300678670) (lf 958569) (lf 958569))) (node (node (lf 14429642899) (lf 139650862964862) (lf 14429642899) (lf 14429642899)) (node (lf 11953832472922519257092) (lf 8264925065921484406828) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876069) (lf 138004279984232) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 7969876227838769135638) (lf 3293449) (lf 3293449))) (node (node (lf 100617059377319) (lf 900814488306286608) (lf 100617059377319) (lf 100617059377319)) (node (lf 1044945627757707400) (lf 1080969475363045422) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943819) (lf 5534689829625983565832) (lf 16040943819) (lf 16040943819)) (node (lf 3162451) (lf 1153056755543883812) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13221666949) (lf 139646432993296) (lf 1099008059235991632) (lf 13221666949)) (node (lf 7010555477762724118670) (lf 9297933718055750565916) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832672917) (lf 963882483328925772) (lf 14832672917) (lf 14832672917)) (node (lf 1153054011731804336) (lf 891809492638416908) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 918820095354028164) (lf 107215270035502) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1564843) (lf 963865989043896366) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 1130537656284774412) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719085) (lf 675621313334919188) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 237595) (lf 1080976073842098252) (lf 237595) (lf 237595)) (node (lf 12027664485213765386246) (lf 1008906383632629804) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676933) (lf 140754334285892) (lf 15906676933) (lf 15906676933)) (node (lf 3473693) (lf 7305658340891777351716) (lf 3473693) (lf 3473693))) (node (node (lf 128104984289447) (lf 12886376464) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928820162573) (lf 9372080992216517935150) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873069) (lf 738665111048454152) (lf 132507057873069) (lf 132507057873069)) (node (lf 3539297) (lf 108863462965318) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208302727) (lf 918841536836894748) (lf 1153056760107286632) (lf 11208302727)) (node (lf 864788446912544936) (lf 1008905283047260188) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 103367511432038939215151126) (lf 8855355999663247949896) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461493) (lf 972854491232206860) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171591) (lf 131954483036272) (lf 1171591) (lf 1171591)) (node (lf 12684992669) (lf 138550680289404) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 1130537656821645332) (lf 8523604055) (lf 8523604055)) (node (lf 1153061709118619838) (lf 1044931880506163220) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1843357) (lf 1135039060579942512) (lf 1843357) (lf 1843357)) (node (lf 57729259987013) (lf 8265060173910305767468) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 17181925456) (lf 16577798375) (lf 16577798375)) (node (lf 3506477) (lf 1107982276363206692) (lf 3506477) (lf 3506477))) (node (node (lf 15772000427) (lf 109964048269328) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097464460) (lf 1080973873812209736) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8855504637150434525356) (lf 8707745983091911983112) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3457393) (lf 1108015262517346412) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1153049061109858372) (lf 1204359)) (node (lf 130304007577741) (lf 1135024762163740688) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843385361) (lf 117660630564950) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773485231) (lf 9003056017858387312648) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 109962438189190) (lf 109964250382408) (lf 109962438189190) (lf 109962438189190)) (node (lf 1098981675319574692) (lf 8265042150715703230492) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5973401673) (lf 9372081014206750490710) (lf 5973401673) (lf 5973401673)) (node (lf 1144050111280365750) (lf 7305649321597894688782) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1946329093) (lf 112163273834572) (lf 1946329093) (lf 1946329093)) (node (lf 17248559281) (lf 1135024765116842070) (lf 17248559281) (lf 17248559281)) (node (lf 1876163) (lf 1130512369261789222) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 7305649325995941199894) (lf 3187075) (lf 3187075))) (node (node (lf 125906229469349) (lf 12886278160) (lf 125906229469349) (lf 125906229469349)) (node (lf 119310502125765) (lf 1135006073821823022) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108474212521) (lf 140754334679156) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424585) (lf 1107975676206120996) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630618117) (lf 112155286855696) (lf 1153056757825585222) (lf 4630618117)) (node (lf 11142328850567594819598) (lf 1008898685977493532) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14564352197) (lf 1144031965311123542) (lf 14564352197) (lf 14564352197)) (node (lf 141303419363565) (lf 1153003977374351372) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 42334217707533) (lf 918828892922937388) (lf 42334217707533) (lf 42334217707533)) (node (lf 516157) (lf 9372026939125384740892) (lf 516157) (lf 516157)) (node (lf 778315) (lf 1130537656016338952) (lf 778315) (lf 778315)) (node (lf 1024123) (lf 972855590743834638) (lf 1024123) (lf 1024123))) (node (node (lf 963870385950048390) (lf 963880277192015939) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13758963909) (lf 105565197271084) (lf 13758963909) (lf 13758963909)) (node (lf 7047258149) (lf 138005219508342) (lf 7047258149) (lf 7047258149)) (node (lf 3162383) (lf 972859988790345750) (lf 3162383) (lf 3162383))) (node (node (lf 127005875314855) (lf 1080958476085461008) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 7896125293534955274286) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 7969660047360073564168) (lf 1941613) (lf 1941613)) (node (lf 3490135) (lf 882796791798988838) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1006706695) (lf 878296495806578716) (lf 8707908156658962727000) (lf 1006706695)) (node (lf 8781505959783715618958) (lf 864786796436111388) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 990910679371776148) (lf 1144026468424073292) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16443662547) (lf 1071953477733564428) (lf 16443662547) (lf 16443662547))) (node (node (lf 918828892453707908) (lf 1008913530592428078) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 2056363) (lf 12886376616) (lf 2056363) (lf 2056363)) (node (lf 8389369885) (lf 1130531059349127182) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345131228) (lf 6125057704176870785044) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478164998020038606868) (lf 1144026468625399884) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 14430052551) (lf 900825490133680172) (lf 14430052551) (lf 14430052551)) (node (lf 15369543845) (lf 1130531063107223622) (lf 15369543845) (lf 15369543845)) (node (lf 3195173) (lf 8781397866791225835556) (lf 3195173) (lf 3195173))) (node (node (lf 128104447385737) (lf 123157382692880) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827885064449117683724) (lf 123157517598816) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091621) (lf 1153012773199069192) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178857) (lf 118759067680848) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13355835527) (lf 1008913529384468508) (lf 1153056760912593012) (lf 13355835527)) (node (lf 1080969475564863656) (lf 105565331357724) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 135804250415303) (lf 9371909869724328706120) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 1107962482066587660) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898509) (lf 139651064430718) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564735) (lf 117660630450262) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 138000521674774) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304359002337) (lf 1153029266679037972) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 303139) (lf 774704900767711248) (lf 303139) (lf 303139)) (node (lf 44535120453641) (lf 8265105209906579554348) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 1130537661385048152) (lf 16040911047) (lf 16040911047)) (node (lf 3277107) (lf 7969876235535350530084) (lf 3277107) (lf 3277107))) (node (node (lf 1417261) (lf 131954281152528) (lf 1417261) (lf 1417261)) (node (lf 13624729743) (lf 1008918478797406284) (lf 13624729743) (lf 13624729743)) (node (lf 1957999) (lf 8560181037701221892104) (lf 1957999) (lf 1957999)) (node (lf 3309943) (lf 891820483728162884) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1335435) (lf 11275624464) (lf 1044943972181082182) (lf 1335435)) (node (lf 6936768500368374268044) (lf 1144037459110920208) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396716465226405969936) (lf 139650863120510) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16040911023) (lf 1153051256106614792) (lf 16040911023) (lf 16040911023))) (node (node (lf 9597722763) (lf 112163273637964) (lf 9597722763) (lf 9597722763)) (node (lf 1098981675319459988) (lf 8265060165114212745244) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510288969) (lf 1130480481410842632) (lf 6510288969) (lf 6510288969)) (node (lf 9372058511608756486326) (lf 8707601871202370748430) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99516339626117) (lf 123158187999299) (lf 99516339626117) (lf 99516339626117)) (node (lf 614467) (lf 1144037461929738336) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1130534359494672422) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 8707601875600417259542) (lf 3293443) (lf 3293443))) (node (node (lf 8412490009117514285188) (lf 123156577386512) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 119310502125705) (lf 963870387493060654) (lf 119310502125705) (lf 119310502125705)) (node (lf 8855486620552901755048) (lf 7305541231908302716936) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375437) (lf 8781623046772594769956) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9463472261) (lf 123156241842192) (lf 1098997064119550032) (lf 9463472261)) (node (lf 105015240155303) (lf 6420241642551826022428) (lf 105015240155303) (lf 105015240155303)) (node (lf 14161584277) (lf 1135039059707527280) (lf 14161584277) (lf 14161584277)) (node (lf 141303419363505) (lf 7305649320498383061004) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 95118293049483) (lf 1008913530458210348) (lf 95118293049483) (lf 95118293049483)) (node (lf 516123) (lf 918828893258481708) (lf 516123) (lf 516123)) (node (lf 1810635) (lf 1130493675819008012) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 8560262105793049591822) (lf 2056435) (lf 2056435))) (node (node (lf 188425) (lf 1135017065582231619) (lf 188425) (lf 188425)) (node (lf 13490495621) (lf 1008905284121002028) (lf 13490495621) (lf 13490495621)) (node (lf 7852564549) (lf 1130522266879852612) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 1153040261929697302) (lf 3408145) (lf 3408145))) (node (node (lf 8486322024707362447522) (lf 100067235446800) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1679563) (lf 8265105211006091182126) (lf 1679563) (lf 1679563)) (node (lf 68727060930605) (lf 6124994647185017716744) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539291) (lf 1153040263003439142) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1543626759) (lf 100066027659292) (lf 8781713147352444665944) (lf 1543626759)) (node (lf 132503030849709) (lf 8855220867485170778140) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098999269854576788) (lf 1144031965982212182) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16309182643) (lf 882782498147827724) (lf 16309182643) (lf 16309182643))) (node (node (lf 9961448974183116652550) (lf 12886376515) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8389107741) (lf 123157383282784) (lf 8389107741) (lf 8389107741)) (node (lf 1810637) (lf 1130494775867523092) (lf 1810637) (lf 1810637)) (node (lf 9335178535360133824700) (lf 738671708118220820) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12684861581) (lf 1144031961552699459) (lf 12684861581) (lf 12684861581)) (node (lf 118210990497927) (lf 1080969475228827692) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 1130538759688732742) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 882802294994272292) (lf 3162407) (lf 3162407))) (node (node (lf 8560081976655523119240) (lf 12886392848) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130305886871749) (lf 112163072409676) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091565) (lf 972874285662797832) (lf 139104396091565) (lf 139104396091565)) (node (lf 3244397) (lf 17181311056) (lf 3244397) (lf 3244397)))) (node (node (node (lf 7305658333200028598407) (lf 1134996726765027356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12148170899) (lf 1008906382558887964) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 9298122895628379537484) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798679) (lf 8781623033578455236620) (lf 7986798679) (lf 7986798679))) (node (node (lf 1225023080250851340) (lf 112162401181772) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1581247) (lf 139650863005822) (lf 1581247) (lf 1581247)) (node (lf 141302345474265) (lf 137998776270870) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358772929) (lf 972858889278717972) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1351843) (lf 105563585478672) (lf 1351843) (lf 1351843)) (node (lf 48933703852101) (lf 8855446056262632734764) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 1130534363923857512) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 891802891542118436) (lf 3350935) (lf 3350935))) (node (node (lf 11068532857727317475340) (lf 963880277192015888) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13557612686) (lf 1008923976355545174) (lf 13557612686) (lf 13557612686)) (node (lf 13503521126143666995246) (lf 972852292208951304) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3219847) (lf 972885277557784644) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 140750642348100) (lf 77978150488493595035746308)) (node (lf 130304007577771) (lf 963882476215304208) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843418185) (lf 1135030263480287328) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 140746615816200) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9740205138888510980100) (lf 1144000075715338268) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8929043885775664726162) (lf 918839887569453084) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108004270019068054) (lf 9298239989218691383372) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204310421687) (lf 1153056753933271052) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10134659219) (lf 139650191573059) (lf 10134659219) (lf 10134659219)) (node (lf 1564847) (lf 1144024267790205000) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 140754333909014) (lf 843877) (lf 843877)) (node (lf 1157564759124345056) (lf 8707908119275567382548) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1315106069726666786) (lf 1080949679992307728) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 57729259970569) (lf 9372080991117006307372) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161865) (lf 1130537662727225452) (lf 7584161865) (lf 7584161865)) (node (lf 3293509) (lf 9076689887159191650340) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1089541) (lf 12214362128) (lf 8560262136579375169606) (lf 1089541)) (node (lf 8707709976289488437388) (lf 783718704608559132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12470512451469747699730) (lf 963882482657837132) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 62129856946257) (lf 792711609138135052) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13624500363) (lf 131954482937968) (lf 13624500363) (lf 13624500363)) (node (lf 135801968320663) (lf 8855401011470265925660) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509769) (lf 1130511267736879112) (lf 123709622509769) (lf 123709622509769)) (node (lf 974953) (lf 96766553358350) (lf 974953) (lf 974953))) (node (node (lf 1237015) (lf 138551351337084) (lf 1237015) (lf 1237015)) (node (lf 1728707) (lf 864786797509853228) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 138001998282822) (lf 1990851) (lf 1990851)) (node (lf 3514795) (lf 972874286602321942) (lf 3514795) (lf 3514795))) (node (node (lf 10847144907794593103878) (lf 98967589584912) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107668906121) (lf 918839888777412654) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 792711608869699592) (lf 16040960235) (lf 16040960235)) (node (lf 3178833) (lf 9003056033251550101540) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074117765) (lf 138549404860432) (lf 1108013059601662032) (lf 11074117765)) (node (lf 131403384971431) (lf 7895981168451274506268) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564237461) (lf 1080973874617516104) (lf 14564237461) (lf 14564237461)) (node (lf 1153054011731837160) (lf 9002749775282748817420) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 112711552835717) (lf 100067236405294) (lf 112711552835717) (lf 112711552835717)) (node (lf 1548459) (lf 100067236446254) (lf 1548459) (lf 1548459)) (node (lf 137453719142602) (lf 137998105182220) (lf 137453719142602) (lf 137453719142602)) (node (lf 14020088513050675216444) (lf 9076861011850404134926) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 729109) (lf 1008918477656555596) (lf 729109) (lf 729109)) (node (lf 8412634141899923931268) (lf 900819992575541292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 1130538759554515012) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 1153056754604359702) (lf 3424537) (lf 3424537))) (node (node (lf 92919941079177) (lf 1080959575597105168) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 9298167915131978907694) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 8559964864919107715080) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3473761) (lf 972885283463430212) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4765048839) (lf 900827138327379996) (lf 9003074085033454960744) (lf 4765048839)) (node (lf 132503030833321) (lf 900818891990171676) (lf 132503030833321) (lf 132503030833321)) (node (lf 65426780905495) (lf 1144046259633373296) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 7969885229540465754124) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1171595) (lf 123157383241824) (lf 1171595) (lf 1171595)) (node (lf 12685058221) (lf 117659959361622) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 1130522263658627092) (lf 16980353181) (lf 16980353181)) (node (lf 14093884496544365527102) (lf 891809493175287828) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1564815) (lf 1135030264486920288) (lf 1564815) (lf 1564815)) (node (lf 1646665) (lf 9298059827641410191404) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 138004682096720) (lf 7986798631) (lf 7986798631)) (node (lf 3375405) (lf 1062946280089419812) (lf 3375405) (lf 3375405))) (node (node (lf 3154485291) (lf 131953610063888) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629901) (lf 139650863104126) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127393965) (lf 882780299124572168) (lf 139104127393965) (lf 139104127393965)) (node (lf 3342703) (lf 140751985311832) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 9076770969544670511172) (lf 1335429)) (node (lf 97318390243469) (lf 1144026463994478608) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843418129) (lf 1144052855897833596) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735727) (lf 9076770936559321677832) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 109960357789828) (lf 12080971939) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702859460757) (lf 1144019868938387484) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287348809) (lf 9298167937122211463254) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310192311) (lf 6125057700878335901710) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 945853788350218387) (lf 109964250579016) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 17248559295) (lf 1135019267558703180) (lf 17248559295) (lf 17248559295)) (node (lf 1892581) (lf 140754334023716) (lf 1892581) (lf 1892581)) (node (lf 1157564758318907584) (lf 6125057705276382412822) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 95119098552453) (lf 95668786282512) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333745161) (lf 963869287981432878) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108608430249) (lf 1130538762373087342) (lf 128108608430249) (lf 128108608430249)) (node (lf 3227975) (lf 1062939679261327396) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630585349) (lf 13087801360) (lf 1153049061244076102) (lf 4630585349)) (node (lf 11142328850567594852390) (lf 900812294920405020) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309215443) (lf 1144026467752984652) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792662138960) (lf 8559955859918876213260) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 42333143932939) (lf 98967590559788) (lf 42333143932939) (lf 42333143932939)) (node (lf 1107986125593821334) (lf 9298167905236374257692) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761939) (lf 1130531058946473992) (lf 761939) (lf 761939)) (node (lf 958553) (lf 891790796914212878) (lf 958553) (lf 958553))) (node (node (lf 12282159239) (lf 139650862661699) (lf 12282159239) (lf 12282159239)) (node (lf 97926681079912863791333380) (lf 8855220876281263800364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 138004548419692) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 1153029266813255702) (lf 3326217) (lf 3326217))) (node (node (lf 96218610196615) (lf 918828887084204048) (lf 96218610196615) (lf 96218610196615)) (node (lf 8560262138234951729288) (lf 1135012670891589678) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 792714907404632072) (lf 16040943787) (lf 16040943787)) (node (lf 3359063) (lf 972874287676063782) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221798021) (lf 139651063988240) (lf 1108015258624950352) (lf 13221798021)) (node (lf 8781505959783715651750) (lf 9371720694350722990108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16443482261) (lf 1008918479602712652) (lf 16443482261) (lf 16443482261)) (node (lf 1153054011597586608) (lf 96766419140620) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 918828891447050372) (lf 918841538044854318) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056383) (lf 1008901985317683246) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 1130538755796418572) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719069) (lf 7969669061156398088212) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1286173) (lf 1135019264605519939) (lf 1286173) (lf 1286173)) (node (lf 12027736542807803314182) (lf 1080963977670688812) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676901) (lf 108857020432411) (lf 15906676901) (lf 15906676901)) (node (lf 3490077) (lf 747687703466000420) (lf 3490077) (lf 3490077))) (node (node (lf 128104447402121) (lf 109963242962960) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 12886393012) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 7969732104954111623176) (lf 139104127639757) (lf 139104127639757)) (node (lf 3162467) (lf 972886382975057990) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355786375) (lf 963856087936163868) (lf 9076870070726705397868) (lf 13355786375)) (node (lf 1080961229026328744) (lf 1080962877085319196) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 103367511432038939215052822) (lf 9298077857433082495048) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549813) (lf 1044912086343876620) (lf 16980549813) (lf 16980549813))) (node (node (lf 11745222791) (lf 138551552802940) (lf 11745222791) (lf 11745222791)) (node (lf 16980091053) (lf 139650191917182) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 1130538756333289492) (lf 1843297) (lf 1843297)) (node (lf 1153061709118554302) (lf 140749300727828) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1843393) (lf 1144052852273938499) (lf 1843393) (lf 1843393)) (node (lf 40136939708425) (lf 8855355984270085161004) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1130531064315183192) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 140749300858916) (lf 3359023) (lf 3359023))) (node (node (lf 11745452171) (lf 112163071557648) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 1135017069340753992) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368015970476) (lf 1153029265873731592) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3482023) (lf 140753327489132) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 89620666875920) (lf 9076861041537218084932) (lf 1335431)) (node (lf 130304812884133) (lf 1144031961552699408) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192721) (lf 123158188703840) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943791) (lf 9076842994153359736840) (lf 16040943791) (lf 16040943791))) (node (node (lf 109962438189188) (lf 112161460944931) (lf 109962438189188) (lf 109962438189188)) (node (lf 1098981675319574676) (lf 9298059818845317169180) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 5973401673) (lf 9298240000213807661152) (lf 5973401673) (lf 5973401673)) (node (lf 1144050111280234678) (lf 738668409583337486) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 99516339626131) (lf 117660630409302) (lf 99516339626131) (lf 99516339626131)) (node (lf 1153027620231151792) (lf 1144031964371599446) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876131) (lf 1130522264866586662) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 738672807629848598) (lf 3195139) (lf 3195139))) (node (node (lf 99517413499013) (lf 109962437656592) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147973) (lf 1144013273076580398) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 140754334695542) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457353) (lf 140748494864420) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483200005) (lf 112163272884240) (lf 1044953867785797712) (lf 2483200005)) (node (lf 91277957943849737030778894) (lf 1080956280015552540) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443449555) (lf 1080987068085960800) (lf 16443449555) (lf 16443449555)) (node (lf 132507192107185) (lf 6125057699778824273932) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 42333143932933) (lf 918828887084392492) (lf 42333143932933) (lf 42333143932933)) (node (lf 499755) (lf 9372080982320913285148) (lf 499755) (lf 499755)) (node (lf 680011) (lf 1130538755527983112) (lf 680011) (lf 680011)) (node (lf 1040507) (lf 1044913185855504398) (lf 1040507) (lf 1040507))) (node (node (lf 1543675913) (lf 963880284506996808) (lf 1543675913) (lf 1543675913)) (node (lf 125907840344261) (lf 900818893063913516) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 17181925552) (lf 7852630117) (lf 7852630117)) (node (lf 3211535) (lf 1062931982679932950) (lf 3211535) (lf 3211535))) (node (node (lf 100617059360903) (lf 1135001672419213328) (lf 100617059360903) (lf 100617059360903)) (node (lf 7181279307) (lf 8855355985369596788782) (lf 7181279307) (lf 7181279307)) (node (lf 68727060930667) (lf 8559955857719852957704) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359067) (lf 972868784883367974) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1543577607) (lf 783715955829489692) (lf 8781695132953935151192) (lf 1543577607)) (node (lf 8781505959233624260750) (lf 7527055294175667142684) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269854691476) (lf 1008923977160851542) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16443662515) (lf 1098975075497836556) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 1135014320159031342) (lf 1171471) (lf 1171471)) (node (lf 1126004373065187498) (lf 109963243749448) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1843421) (lf 1130533258372415502) (lf 1843421) (lf 1843421)) (node (lf 9445872513900345131196) (lf 792723704303091732) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10478164998020038606860) (lf 1080981565829988419) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15503794375) (lf 918839888643194924) (lf 15503794375) (lf 15503794375)) (node (lf 9003074085041038983332) (lf 1130533262130511942) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227941) (lf 9002758795676143108132) (lf 3227941) (lf 3227941))) (node (node (lf 128104984289417) (lf 131953475846160) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344827939109294114947084) (lf 138550680387708) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823949) (lf 882802293115224072) (lf 132507057823949) (lf 132507057823949)) (node (lf 3211625) (lf 127555160834128) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11208417415) (lf 1080953531236483100) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 900819991501799452) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 9298167929425630068808) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800691) (lf 140746884251660) (lf 8523800691) (lf 8523800691))) (node (node (lf 44531361898505) (lf 12886392995) (lf 44531361898505) (lf 44531361898505)) (node (lf 8523341871) (lf 123158188589152) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 882787998591647766) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304359002305) (lf 891794095449096212) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 319523) (lf 783712100156669968) (lf 319523) (lf 319523)) (node (lf 57730333745223) (lf 8855401020266358947884) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 1130538760896692312) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 8560172045895129923620) (lf 3359035) (lf 3359035))) (node (node (lf 59926403915789) (lf 138551351017488) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040681615) (lf 1080976072835465292) (lf 16040681615) (lf 16040681615)) (node (lf 69826572574767) (lf 8707754990291166740488) (lf 69826572574767) (lf 69826572574767)) (node (lf 3424633) (lf 7969885260326791331908) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597579) (lf 107213926793232) (lf 1062958370958999622) (lf 1597579)) (node (lf 8707709976289488486564) (lf 1135039055815114768) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716473473078722576) (lf 918844287360794696) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114718383) (lf 1153052355618258952) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476770955) (lf 117660831776854) (lf 11476770955) (lf 11476770955)) (node (lf 100617327796375) (lf 8855355975473992138780) (lf 100617327796375) (lf 100617327796375)) (node (lf 794713) (lf 1130484879457419272) (lf 794713) (lf 794713)) (node (lf 7986913385) (lf 8781388847497343172622) (lf 7986913385) (lf 7986913385))) (node (node (lf 10537312389) (lf 123158390112352) (lf 10537312389) (lf 10537312389)) (node (lf 680003) (lf 1135039058768003184) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1130537658029604902) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 9076536757075279380502) (lf 3350935) (lf 3350935))) (node (node (lf 8412526037914533249156) (lf 131952670539792) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595147913) (lf 1008906383766847534) (lf 128106595147913) (lf 128106595147913)) (node (lf 1049465172316979368) (lf 630578719991365640) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391821) (lf 9002983975657512042532) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000343173) (lf 123151745310736) (lf 1108004263508508752) (lf 10000343173)) (node (lf 97318524477583) (lf 810742501396021276) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443400341) (lf 1144052856032051324) (lf 16443400341) (lf 16443400341)) (node (lf 141303419347177) (lf 738667310071709708) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 112710479093899) (lf 1080971124496269356) (lf 112710479093899) (lf 112710479093899)) (node (lf 417835) (lf 963864889532268588) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 1130494775330652172) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 9002983963562884136974) (lf 2056427) (lf 2056427))) (node (node (lf 5972877321) (lf 1135017070347386952) (lf 5972877321) (lf 5972877321)) (node (lf 125907571875973) (lf 1080962878159061036) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564517) (lf 1130531062973005892) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 1153049058022850582) (lf 3457297) (lf 3457297))) (node (node (lf 8486285992611741450374) (lf 105564793585680) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15772262603) (lf 8855401021365870575662) (lf 15772262603) (lf 15772262603)) (node (lf 62129722466349) (lf 792716006916276232) (lf 62129722466349) (lf 62129722466349)) (node (lf 3318163) (lf 8707908129171172032550) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 105564056289308) (lf 9076861052532334362712) (lf 2617368583)) (node (lf 106114751783081) (lf 9297942725255005323292) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761367) (lf 1080987068757049440) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 7969876222341210996748) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1215980696489771014) (lf 13087801524) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12953559221) (lf 138550546071676) (lf 12953559221) (lf 12953559221)) (node (lf 2072797) (lf 138000521658388) (lf 2072797) (lf 2072797)) (node (lf 2089087) (lf 7969732111551181389844) (lf 2089087) (lf 2089087))) (node (node (lf 14832345229) (lf 1144031966183538774) (lf 14832345229) (lf 14832345229)) (node (lf 15503909063) (lf 1135012670757371948) (lf 15503909063) (lf 15503909063)) (node (lf 7047274535) (lf 140754334302278) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 891809494249029668) (lf 3211559) (lf 3211559))) (node (node (lf 1044928033423917192) (lf 109963377180688) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 117660630548566) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057627309) (lf 1062946278210371592) (lf 132507057627309) (lf 132507057627309)) (node (lf 3162479) (lf 1044953872617767000) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1122313) (lf 1134992876326379548) (lf 1122313) (lf 1122313)) (node (lf 16308936883) (lf 1080963976596946972) (lf 16308936883) (lf 16308936883)) (node (lf 135804116164759) (lf 9371909871923351961676) (lf 135804116164759) (lf 135804116164759)) (node (lf 69826975260759) (lf 9076770938758344933388) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1225023080250851336) (lf 117660831891542) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 17114341567) (lf 918844286421270600) (lf 17114341567) (lf 17114341567)) (node (lf 15101305049) (lf 1130522263792844822) (lf 15101305049) (lf 15101305049)) (node (lf 141304224686305) (lf 1044916484390387732) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1368227) (lf 900805692213133328) (lf 1368227) (lf 1368227)) (node (lf 57729796874309) (lf 9298167914032467279916) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 1130537662458789992) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 7969885242734605287460) (lf 3547567) (lf 3547567))) (node (node (lf 11068532865973856059404) (lf 1008916274136809488) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15973564558) (lf 1080981570393604182) (lf 15973564558) (lf 15973564558)) (node (lf 13503584176538450182190) (lf 1044909887320621064) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3375485) (lf 1044942872669454404) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p38191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15bc1cb91ef8a8e167a8f6c78d22a947ae3228f96a3d301140ac809f040a032a8f3d1d51db9476e0bb805923b547961cb8598a3973e348ec91caa3c30c648f051e387be131a8f0c02f066147668ec91a2a3bf07c416b51dd82ee476e2b381a8a3b315bc191839b06ca11dc8da51cb9efa468c8e58f8ca3af15c40e686450b35472e8e891cb1f2a15948a351d5888e0cc47b951cba3963d3c8e9d1b50ae205fc15381c1039a3d828e5c05b23a2472c04351d1805e00ac76e84471ee5473e0bb8569035147363c891b3034d472e397877d0f2645528e4c31b0aca11841a851c78482442a8e2c4290915470e28184aaa383111c76e51bf8426081416b51bd88f246be8d784aaa3771c7c7c951b9a18e1e328dbc079236b04f478b51b38f7e1d8a8b9d1730f0146c6034806b02d146be2818f96a2c715cc3759163235b148431051ab869e46a689d87d4a34f0c6429e8330a34b1df43c9834ea34705247c5434d86360d328d0c429090d467e022815922b538fe01680291c7d46762b2846706a11cb63df872ca33701ac04942b18af201bc1b242af855e0b2c1585199807a45b28cbc5450b3d44b60ba912ca32b1b342f483bd08820faa8c9c04100de024a8c8c135001a023a06ec0dd231f1d8439cc7f30e71463623b8364853b064c0918299853a0b1414c518b86aa120a862c07b2189434e18490d2a3132f9416d8b34a30f00f40468013019d17ce1de83fc8bdf041c09245118be614442f751858d6a134405a86db0b8a07fc8c1c8050ed71fbc3b5478b8f16455221ec43d098d460604e80caa2ff194c33941c386060c1c0e1517986020aa28b8d17122f240da8bec50f22f7144431051798d5e41128bbd03b206e189481c5175816a2a728b9c7fb0f160d3a0c4c175006607dc0c451718d621ab481e516f82420a5a8b6c09d019d45ae04e80248d371aec35c870a8d2f1a5c28d869aa2d33f647ed86251fad459e0bf91658af6070a1edc2fb07b51dee160877f0ef5458e2b986eb0d29458621984e10232115a8afc21f044e07ac066515d8d2a1a4c1538484a2b7027406651158856197a7f5d1151fd545660c081eb0049455e3758620a28f016c8a351558ad20d3e18d834ea2a70c6c0338350a2a309ec16b514f82fe15dc295514d8eba1ca28a5c75d0fa9452689d87a6a28f0c6c1a780870f161fec3945145871a0dcc654514383d20932841c6b52105450629586bd0cb2131a89fc3a10b3120062b5859a8e43200439087f78f8613d2391c7230fed44f626686c2865f0c64197434b86360d2a89dc7fb0f1544e60ba81888d8b1ad4362513780d6023a361c6b50d8544be35e912ea26b0c64299837f065d44ce10382d6a26310ec263512f8caa131a896c535006e062a895c66f0db144a618586ee81a3034400580d4a24f137419a83eaa24b1aec34786eca24719ac332852aa2431adc33d86e08db70b6c2e286c889631aec17f86fd0dda15cc17284db0db6169c04b43db83d2096c12943d587aa12c41ed511f89a216ec841511d8d761bf488dc2ff0ddd1c6627186da812f1ae436c86db0ca6152c2954095812e002404a4717800e1c6438b51198036028409a847f098d445e27b86e721ff41fc3e047478ff21d1a75fc5810afa43fc3588ec109020a9c34c86ad0ca63afa7f5cfdf0d523faa88ac6b10d4e3f92889c3090de144462a481c90b39443e23a8364a21b10ec22584c6a21705fc2b881cd037d4426153871ea20f0a0c16b510589ba0fb2881c27b0555411e88190370d52411a881c6b10d4e40fa880c107026943fe35486a71d791bc635d86f0a1fb0c840be804f004943ee21484c6a1f3137426347df8ff61f7a3c3c555009e0d1a3adc7bf0f0d1d563fe87548e3f194c34c423d8e3e1d6a11cc23d04720b5a87bc0b3016a292a87ac4c705920582879c4d921e30ef41f550ef89aa133c5bf50ed8a9e17b2875c6bb038615dc2bd86f0a1d315ec0e050e782fe070a872c1e904b2094a871c1e904b2438630f90df81e2094a86ec11f0232009286dc0f121b307a412950d789ba115286ad0c109ed434e35d861f0ddd43460bf857d0385433e26c83eaa19b1bcc37d8c608e671fcc39950cba1961bf437c8c50a197320437d8c4e8fbb1fcc3ee50c98d721b6a863c7fd0f0543162be81c08f5f20343d750c38e821f0a3b4c8030ed1430684087c28f6b1f2c3da50bf8e461eca85ec25f062d42ee3c387bf0eb142e627183eea16f0b8484f50b58f061ff43eb50b385ee2e92858c5a70bd5202e405862ca15f07a412750ad8ada1662855c5450ce6146c2cc45a3887e131a2d0c5a10a1e168a854c74f100d429e05585b5213d42962b986949017202c40687e88fdb048c1a1845c8e4b1c943f6509585b24252851d07f0ffd42860c0818305ad427e0f48222a1171ae417785e70db91d2e35a908a8e83200c3a547278e4e1d0284ec18d05ce087284dc325064e131a84cc6ab0c61425e2de81fea12b13542de86c8a12709ec848c1e905ce0b5a847c14d09aa0552846c18d04e5422e26a86c68f9f1d4c3aec7fb0eb91c5638a87cf0a191dce3f787728edf20343b75089820e0092843c42908ad42160c981dea10718b436487eb2103200c400507f901a202a83ec0ab044541ee173821e8e9f1c9c3a750798e96200c39e44fb877e0fa227cc4fb095a13e283bc3c307f5) (ReplayFast.packedGroup 6 0x1e5a39fc7ef0e7d1e563fc87948eeb200c3ba42c190060b023cfc8030f3d1de6406877884f31f8c13c43bb8fe60eea3cdc7f30f551cc63fe8730884f1fec213471b8ff61c6a389c7fb0e2514363e9850c8f331f4428644b98f7a12e23bcc7b709711dd63dc84b8884f1eb421343bb8f360eea38dc79907750b063bc82c084f31dd413c40078e36001a389c713000d1c7638e8006a24b01848fb511b80d6480288ac067239d0ac619182b0838705fc0e151118d7a44520c4c53b031143a603391548e331ae438c50d18d76446a862c5712221197e35e865e83e706040f946ed8d761bb2377c6bb0ddd06fe0bf81be837b05fc0de41a182fa06820cfc17d033d06760be819c837705fc0dd45b38d7e16ca36cc6b90db11b5e35c86d68dab1ae436a436586460d92143c183050d1b7635c86dc8e970b743a5434786420d1a845c07721d11e2e2bc878a8bff01cc2ff4f8b860a44927bec6bb22513a5e03d90d08f0f0c843c345fd89c6422a22ec2d1059a0aaa06ac5fd1efa03540308e9702c611726e6c429090517f66e6845d246e3e2c1ce90c48a1314242fe42278a964652110c221058e089a8d2c4bd07fd3e4e30886488437086c16b4f8d81360382198c03906613dce0ac81250036032a78bc39d064611d415840d581aa3df422e8f1706ce0ddc1b68f8b1ee611147c9869f1f193e562d385e89e2f117406a8f7d0aba469406a86b11f2a3e2a22ecf17242a48dc22e8f8aa46f1ac406a522f80da48ba91ac0430751478e2a691e2a46709cc8488274a1270c0484951ab820e48ca3b2c77d0ec93e563538f950af611e415391aaa4670a9c09a523187820fb2917c1cb011948b61de83eca457010c914c069011d46de2b991b6a44f452c2c4522580860e8c8cd521f8b4e41da90cc135001a0232874c17f054e43a28d4d1a90b11485e8df815d019546be1de83faa18b11dc8d74331863214cc1984edd863643126e6cedd1f1605246e65213878617a2907c15923d70c540b9444da35a1a4a21ec44d087947660bb822b034d47361748172835305dc0d451cb82ee157c0d451bd848245928ddc17723ee08ac8e64edd9b9a050c22e8edca36f1bac349516580ee05fc1539164a357035435691baa22f15741a7510f82b20492885c0e90049431623183508f7705fc15390c48f6711a425c87b30ff21eea22ec0d50d5a11727c8c55d23553e3e2d484c69f1b46f47ca4f618c3e444a71fc0791c7d10e621c84c68f170c8c03c848106c906ae26e845681ab06ac06a806f241d03566e681ab236e1e2c6e68f8d035603547c78f930d463e548878f8b070a3dcc8f88f6123a13e3e0d580d506ce3e342b7878b0a8a167c2cc8f61a3d607627a7c4eb222d1e2e0d580d506ce3e342b7807b0f16472c0e7859f0a8a48647c680d506ce06ac71f92168f1737347c681ab00f647620d5cf611efa442c3c58dcd00da3d3c2b4817700d23a5c02980d506ce3e340eb85a10c4618ec3208f911f1e08ac2d287e703551e2e06a8f7d06f21e2c7c551d5877a131a39ac7fb0e691f863f987e0a2173df488591d4a4130d9c04751d581aa0d9c7c5836b1ee60de48e08dcca21703541b38f8d1ec247546e681d72215479601f8092a3ab1e2c7be47e78bfa1d943be87e6a383010c047478b81aa0dbc3c58f728eef20343bb82c08f17050c8e043f189ba0fc206ac0d50f1601bc8db8dcca3a315bc8f2478b81aa1e2c7c6423b84760b5a8d1c6530d251e2e3c5806b1e2e484c1d3921f01291e2e7be8dcd0f16468a8dac46324111e2e02991b500ee3d3c8e8831b02863b743c587fb0f0247528f9c5430b4e18cc2f651d5a3e64752911c507069d482618d9208a4430bac14952098ad2482206ac0d51b9a483e7c6920f243f075c7b0521d82fe431290bd2171e2d486e01f808ea433024c01f8458a42f024c01f921582723b7222ec4491f25116622c84bb08b9481604d9204a3fb019c8fe521382823e2a908c2e10439483e04a83a71f16051c76e920d807e0232902d2052391482e2b4806706361264904d1cf0fca0d42903c34f240b0384901c7390f1d47b632285450ada166a3c1c7830ffa019c8f65201807a02328f7c03d011d472e2b881cf074a47ba06acf8d01aa472a285c50b0a0e06a28ffc4c10905478e190804923c5035606a91a2a34b3d3c8d291ce81ab03540a18edd23e7111c22491f31ee547f68e487e523b947e61de83fea3cf05640b991d389ae14128d9c5a50b8d46360ac80cca21747ac2d04e3f8ade0c8c71f40d581aa47647be4e3f873646323fac42d098d17fe11f910a81ab17fc3fa8027005e00ac71f8f731dba3d841f28159042a03523fad1b30bfe150c2b887f51ec117fe0418f8f0bfe46ce8f38f4e9f2f0c6c8ce91cf0fcb46cc3c845ffa3a63e542b2805b069201fc2b88f61221607348e3822923f23e443c885a50f7e1f942ff85fd0dbe188c7cb859b0b420c542a3870f0a060eaa8f3c14923ce3e2a8f1c3e5068d474e8e991fd1ef90f8e1f191e2a3fb443c8d151e58a8e47928e9d1a323a63d3c8e891e7863601648e7875f0ffa1e0c0a191e6a3f70c64198510f864615b41cd910ea3f3471c7c891f78ac20d3a8fac159008a03328d2d1a50ec947ce29e8f928feb0734320859a854b0a8415282d68d07159418d919d08ce1e4434187bf0fe907060bf81c0a3e3)) (q (ReplayFast.packedGroup 6 0x45cc90bc6b11ea145ce02f86b10ec31d847ba50cd804a060c90b90a09f3f0f1c1e480cf042a3e6a3b0c6a71f42157c0d486ad0eba3e7c7d187d50ca647dc8db86291f39142e38e836701aa142c91f9245219a1d847a691731e95433671e919d1c6d1d8602f90eb0ec243347b8524586ce48fc1d186b11efe3d443b08e40a47f3e047a98e430ec3017c04d80f521d248f43c7450b8e3a0d9c06a839d073248fc2858f511c823e6439bc05f0abe4332285d2670a1603d4922450b8d623d4c721805f013600d406f87370e72431c3b0850b065d499e1e592458d62390a91fcf771e9638ec02f855f035203d404d923ea19b46143c08f7b8eba06a2744c3bd224d1c767bd90cd00da1c747469245012600fc744471da19a49e438e51bb9e2a3c4c718806101360f2c8a5d14b01c11c7604a80d51ef61c7486691bb00ba01b484b81cb1ebe050493352778236043a933cf651ec615748f7834f1c721e3486391851eba11143568f6aa30b00d48c2525b9f0a3e24926c653236d46ee03690972376024c021803d24b546ee0e58f10a19b433438e8f7b23764934788919d02823d8c8e18f5aa49b494c7af51bba4e643368668e9b0e3a3a3c8dd924ba33a3a528ddc2b1236b1a9c75150cd812a46d438e90cd1ebe46747a450cda36a1c747bd91bb0e3a3dec06a90cd249600f4047801300ba10040b485f307fa0c1c18580cd019e16b40ac82670c4249dc2ac834f0f261d9488a9266a49703d4926919d1c7946ee78a919d1e1d46d638e8f7b01aa01bc15882af23de277c07a8e430d4e3922866c9df104f0c0c0b4471d9ef61c7474680d5219a209c929924b088e3a2609c8e88904f46ec74d91b505621114751869f1d411c7638e882724f3073c04a527782723b6a413c71d00da425c8668f7b104e035238ec71d0129499e09c8ed4a477010c8d5c547068d457630884008e3b1c740eb90cd23863dba875c55f0ad23e0238ec0d50e3a43347bd8827904e4574223813921d53c7e13d82948e3b03547bd871c9db3076c04a471d856201bc84a83650ab23c7c15791ef011e486c0138043235648ec07a809b0e3a040c770837f1db144662b6859ea19b035488c90cd24e6499a93ac1411efd49ce0eb8094834b1d740d25119a23249c6021806f011d49be1ff83bd24db0284066526b84fa043a934c6390b31499e7b183711ebd468e2b691a2a4cb46e41a8526389ba498622a925f89820faa92ec1cb00da448292dce311e363c5478991738aba018401a91732309496601a9185083648e63cd87849e3f3c6c3538f1ea2334464037909524723dd41bf8f98a4af0d1c2a88456a4ab1534916525380de4252928c3c10151209e78d83731e291c7602f8177104e06a438e87629ef73dec04a450780c24904911908b0ae206fc11480e50e6e1ce4863878f069e141c2b28f791c92493e1e5832ea447018471b8f4b248e026c06f914b8e6e1ce4863878f24460cba7bdd14b039e075c89b806b1ef6425401e804301aa3d7c8ce8e8f249a491c2f989fa9ef701ac8a59095226e010c06a9119238603547c483691ef5492e74a83691d25492607a8e38a297452c04a524180c24924874514ba26e00f4021802701aa452c9208e9b1d2a389474991850f021d7488a8e8f248b072c7485241a29603540359137008600f40068135248200fc922919d249a17cc925524d81ea38e40e58e36a49701ac920919d00c227ec92381cb1eca15741a792498f1e1ce406f809b1c71491e71b83cb1e95491671e80f5139e09ec14982df13d9452e06a806b226e010c01e800d026a4904181802706ca1e2c84b91cf0ab2452c74d8e251d3e3a4c3149185248742d48fb514b80d6490492180f51c8638dc7228e3b00be06a4314914b23ed490e0359241055609ec4e75241a36a48ec07a809b248245768ae8f8106fe3dc2920c365212e15648d5805f035248fe3b0923d8e72037a91dce4306fe38ea91cc38906fa3dda91bd1f70a6600e43eb9215a18e47ea905c3c507fd47de2998588a39f15d41b251bb9d360dcc74a51b59d360dfc74951ab9ea60dfc7a5519da1d246563f29114a323150c2cc5185879644d28aec37306d23dda8aac03107960cb289fc54d068d3ea635486b11f5144ae26083fca253422c75150cda19a3dfc1b98f98a243090488fc577037d446688c8f7f06d23dd288cc37d06e23dc206ec0dd034d43ae77083731db543361c483711f01425e2be8364a12b15bc1b24f97897a0ff27b9c013223120362bd915c900701c48c847fd8d6a447a3fdc0451ee511362b9844c8ff315848dd468380ca1a0a3f9c4a124151fbe03391b48fdb0b6c8c247e382fe43aa3e9c2db212d1f4603b91aa8f97018c28547c980ce3e5a3dfc31b23391b6e35a86da8f7b1ae489544b1896244723dcc4ed22411ede2a3913e8f5b1be486646cb89ba1fb20aac14d02a9061e35a86ca82eb05d40c3418b82ea062a0abc14d02ad05460a6815082a705340a9432b86320caa196c31906590cce18c8332834b05dc0d2435186360d420d3c177034d1b8e35b86e28dd31adc37446e58d6e1b92370c6b70dc11eae35a90948d8f1ad4363435386360d4a364c6b50d911b9e35b86e68eff0e0c19847518efe1d423a1c77f0e851e963e587c88efb1f2c3d2472f8efa1cba38ec7bf0e391e463df87908f471fbc3d147978fde) (q (ReplayFast.packedGroup 6 0x1a9613d8292883b15ec0df41a58e3a10741ce848d0d4a3dc404c836701aa3d7c03681cb224248047c18e3d0c5203d40d247bb8506444202ecf131c7601747c6473383e214aa2d1c4c107fd107620e8f63089f1ac47b240e5877a0f148c640e3889e168a002c0e5000a038a20ec09900da072c06a841d01ea391404c806d03961ac4721441d8132072c38e80d5083a026493a8fa90f761cca722d2011c81390e9008e42883b3dc4352841d1efd38de3538f6c8a173d947ae855d0d4e1ab41a7850b22763d52715c5190bd11cde03691212402391239ac09f03e51a963528f81074e3dfa352c39d073e3e6220ec06d06ce0e747b181cb224248047ce8e410c5206968c283cb24f1026604c8e9101323d2438e8735074e0d9c20e80d5013206943528f6302823c4239ac0990e3a0d9c20e90e90f261d9439b8f648d4b446c9249240883b035438e81a501323d7c1b3839d073e01bc1cc92011ec649247b28f5d1c7246141e587850f361a94355850b08390cc62b585430c66166a06fc5430b3502660d2871d06ce035404c8e8f1c563a5406f8e99074e0e8c74d8e930e6a0f2c1988e249c570e7406f8e988e6b14cc76d90e886630f1c1e49187042a3a72081c6a70d5a3a8c750924d1d49037e35886af0d523a6c7508ea323da3a9204cc1a50e3a0d9c06a8331074e0e7c1d28f0f0e3a0cc41d2839f074e06941b380d500be037c7bf8f75063615a4874878d0f1e1e4c86387390eca4554720803d2402446c0098f191f3e02640818f9b1dbd040e02f8177020600e438b80d9034d026602f90e90f1e1ce43c691551c82431c91184ef1f46483c04c80391dbd037e38e83a506ce035439a856921d21e343c990c70eca037c07a8e371c8e38ac01f808d002643a43c690c71c6205648c680cb078e0854195853902823c72715c56921d21e3486387930eca03d47238e2b02823b22715c0f521d21e348638e2a9c8f017c88d8f59004e469c72381a70a8a08ac92d8e449c6f38ec88d925881bf017c39a80d50e3a0d9c874878d218e1e3c39c924b01be3b5424f9223078e38c401e92011c6e004c8c64e378e3a0e941cf83a71c6d3b5602f911b1eb2009c072822b24cd38de7cb912b08a91cd638e839f0d5e1aa47c28f8723da3e22198c1a50e3a0d9c06a833100c21cd47a9855d069e1e343c790c70e723d347a883a31e9614cc8aa8e371eb6140c9078fa71da93d3624692168e6b018406a871d06ce43a43c6878f218e1ce439a87611f320e8c7bb91551c8600f4900801322e63e9410a918701960f1c0ac8ee100720cb276dc78d218e0caa3b0c36721d21e4c3b2873780c2472a39ac71d069212341d480431eb21cce35887608663035438e81a506ce0cc47a98f4d00de0e64399433181aa1c740d2873506623e041ce8f9886633dc419483670e6e0e7402f91cb0d5a3b6c19847379efe01bc90087371c811cd602f871d06ce03543588f8100de0e6490087351eed49f6037808ca42f485c7a9527b879244d293cd23908393dc693c839d1ee149e67bf83991ee949d63588f80a44743a48a4841a9e1f3d347a8922302823c3a911d11b1eb238dc01380f524453e6e0ac80cb042a0cac29c8f9aa2ab03d406f4e31828238c2764cec900720cb41e383c9230e085478e4e2b9c564552933d1a701be391c722854524b718ec40051559c624554764524b8e3a0e941d38f75249649660a08f12a497446c06f8e3a8133191419683c91f3e3e6c04c821501c208a4137524789ba49161de83e8a47f0c1416b5173879214e419540df8136037a7acc06b01193d5e26d86d49e373e5c28247339e96480471b924701ea026c8c280351e361e1427787331eb602ec18a814f02e53c6e7a58e37248e4962715c13b1c551cd6721803501ea026c1e587350f020cb239ac73501bd1d860a08f1a834b1c741b381a5074e0e7c0eb87611ea21abc3548f571eb245cc7ad4761a4963d8c7af91fd0d5e1d828f3c4d708a93dc61d18f70a2e7493420041a5834a076a7aac7d523ed1d867b6805f1ebe3dac7b787f9249a3da2285c6291ed23db47b5924d1edd069638e8367034a142c7a9919d1f020e740a08f988a171c741b387610a163a3a3b0c1a50e3a03543b08f550aba45cc7a64f55a3ce3d2c299805d06ce1ac435386ad1ea23d647ab8f5b073a194c7a691b71eaa46a61a78629235145ce1ce9172a3cf0e8c8b9c1411ea11d868b9855f00ba0d9c8e587630eba1e443ea90e902821d841ce8f7123ee1a9c3148f870d5a496c7c1517386ce0e641d1805d23961d8c3c890e924e9069638e8367034a3a3c74d850b8a16492a875c783230943361b3919c9e2b44ec874450b873a1ac474c41a58e3a0d9c0d28f0f0a16467478a450b9e360e743588f18851f196434c41a58e3a0d9c0d2828f0752142c06a90cd1e9a3d2c030855d069e44ec3ea91f70c521a9c3568f551eb63d649268f56a19b43ac02f81a90ec60cc43c890e90d5a3b6e2248f8486631d7c3b190c70f2243a47b883311db53e9e01c91fa851f069438e8367051e142e7c0919d1ea50a3e1d1921707460d9c358919d1efd0696285871d0112022c1b3839d07320c8c06a91731a163d4c7cc8f7700be051c770810702b204948f4813502ca09ec16b90cd237e0c4414780a101a2479c7d383ff078e18f429e832b04e21e0411481a4a2e7) (ReplayFast.packedGroup 6 0x1fec14682891d920b5c0b28f40805708ac38e40039e9640c4225906920de040c70d8d890002009c001802d005e00ac7d590171e1a15548278f791ef63b1c7f6820f1e3a07147e0822b01c2463c38e4f7b87ea10f27bcc1031c3603dc7bc8ec69e973d2c1a484009ef305648c0820f1fd93dd62ad91a89ea73eac2a091fa8897112c7f64f5187ea131a76ec15923013a9602280ca8897112c0818e1b1dba40c482783810716405c82f84471c7e3a9276ec1031dba386a225c44b209d3b6e2a0832e889741bc76d81cd1f82158c0e98fab0206386c7a88e8300523d4c6c480f91ef23c4c7ba8087027a3b1c818872b1e8201d48638755212a3dec23e83f5202e131c0c5853f089641c27c0c53f03153dfe1b7834e9ef30d9c0818e1b1ea23a0c0148f5320de03e4043872b218e3dec7bc90169ef715049274edba09e3b6c80b81031c363d4474180f907960fc44cc4edb9db63d44741906f0206386c82780f9132e3de61cb90311eef15847bac02901f2451a7b8c3bf0b653d6e2b7859c9eab09ec1564f538206386c02c80551f8217fc763478386ce1e0a7a8c1031c3636240a4814320be3c3402280e500b93d2e0818e1b027a3d2a7a6c1431e193d2e0b18f409e3b040c70d8027005a06747d54f158a8e405a789c56300b203dc1158087229a069a787c39b0b3d3b7e0a4905e9db7040c70d8edb20623b761ba904e9db7040c70d91f1202e3b561c0904e9d93040c09e8e1a9d7f15f40df4ea59e8204e47864e9f8072062a74dc06303513a662989017088a41c274ac2e7213d3a4e2a4819c9d1f13749164e498f1208f40c5410382063fb2721c06923dd39062b592689c7701040474e31808208823c1c541227242ec8fd47618aaa067a081ce4102051ce60e5809482071ce47e0810324ba1d84200477f8aaa06723b0c7391f82072c03687611d0600f4048839d1c751d8639c8fc124ba41bc0e587611e1a040c763904f01ea02541cc839d073e405c82f90690efe0f2c31492788e73390c72087611e1a1ce4834878300d638c480b80391c920e7c827903121d21e3486391fb065a14b42a083cb1f563a0c0208e8d841e06723c1cf410ec23c343c1813b20bd1ce639c87839c821d847868e4907460e741d39017206241a401c85330f05392604a8e4382063b1c02f87611e1a075c0e890691f56157c8968f7b0ea539068278367012a0d9c0eb906906e60dfc8189271202d1d863b0903100de390482f839d24351d86720905f007e48bc7e087612436025403581d7055e41a4721836d088e405a721cc11062a41ca3b0ce4120be0e9c83481030ec23b1a720c03f02823d04035808d03ae38f635890689c770e7c39c90689c4b01bc1cf80908f071e0c8fd47e180820232081ce2503ae41a471d901702060dfc82741039c76405c71281d720d21f840814e3b9c4a075c8348e3b245538960348e251c7a405c02183a3012138f67128e3d012a0e9c83487e18fc2413a712c0691c4a3c3439c90690bfe3f047189017007238f40208fab0a8202541b3839f23f61e0c8184e3d80d202441b381029c63010c1d280909c4b01a4906410380d2023404781d7039641a47e081031d061ce41ce904f21d640c2081c03d209e38c408181cb03a23f047d5855f1c4a405c1bf8e3c9c4b01a490485350abe01a42c487d51e2a40c41cc808e8207413c718809d007a01a404883671c823eac29a8e25202e0c841d1839920be40c42ae85890faa44ec78a81031f823d040bf823f069a06ea712c0691c4a413a720c069007a0244827809d041e033c0ce83371c4a405a71ec03b0a6a16243eb90c70eaa0cbc89c83c703ea466271dc3a30e7138c67f6862920de49747e083f920620dcc827862920de0fe48ce90309c4b02343f0c041007e00f47d58f0d1d0646143c4823d22591ce6358905e8e6f00ec8fd471d8abe069a285c5df0c91142612585078aee439a21cc24b223d0d360958024834b490c8c2409986060ab202ec4430871001638e8099000a017474a81a51d1a0e740a08e98834b0e7c74d839d1d7d0176002809900da1c741b380d500ba02340138043007a3a4c71283cb1d22448474f8561034a3a6c1d38e99065a1e0489d834b020611848948e8c834b15848c2878122760d3c0328e8d211646d2081c0651db90176002809906920172030c57b221101760e78e9b02061002002c09900da1c741b380d5034a0e7c0e78571074a06fc1149201000a03d4924808d1c7a38ec39b80270ac244943c6878f218e1f8419691fb081e1422002c099034a073c03692010ae206fc114871d074a0e7c1d3836701aa3a3c030800500ba0d34720809b079600d48a5434d80da073c2b881bf0452480402e8e3100c2026c01a80e123761ce4231878f06990176030850b00ba480c1a640059d1e018406a8099034a073c03692010ae206fc114871d074a0e9c1b3908b1c86471c0028e411f42026c2b29206800b018475280050a0e1ce401a878f23923922752c0611c7648147bc40e3864a038a747c099034a1c741cf806d0802471c7af4e438e3a06941cf84008a173dd42318f12834b069406a871d06ce390c74783a30a153a8e10687358b561cd2750c2f9062d3a7627a87750f85142e030850a9d1f390c747844f1f313a3e7218e478d623d8a722c6291ed1390e0d28349013201b40e591210801)))) (q (q (ReplayFast.packedGroup 6 0x1cc61808730a5c30c2c37652df8c1a3df296ec2d1058a063410f4f53849e094c04e8f52a5b70b9c78e8294a5b313540ab52d7950a02cc62052d5881e03f2969c15725a31d4440486c8a59f128c28252cd80e6459a965c5e70e314b260598156a58f0a4c962c11722b14b0e1858168a58301b40e5809087c30f741f084c6a57f152c94a52658aba00bc299849924ca47ea95ec509073e48ec95dc4dd077a43ea880c06b22014ae623a8696a56f019c7ba52b5a18e4ad2913c3350765069e91381a6a177150485d513980d20ff285dc03b21751fe603387f8a1770cbc85d91389d3f150474f52b58a660cba959c5a70dd618d431050d5a1aa1b22957c047255d4ac602791288b3b19042b8859ca55f153c10c819ca55b19042a185ec9eb719042a18f5aa54b01a49525129842244a2955c36723f509061b38240957b1f3c89c498d931a2af40588a30a47348e419752a98a5e1622953c4d505ba1b2275fc07b1d7d4a9603783fc9eef0dd47bb459d8a8616723f7c3790fdd4a8e31a8316a5430c8c1fd529f93f625fc05c89ac931b25cc4cc80b913194a7605c89a4a53714842f85299809a17ba94bc05b06a14a562d3914e875f0c8419183aea5271b3422952918a3217c2947c48d08a94a363b1879106a54a2e2a9845aa50b44e49428758a513010c01f8454a50f11d415652858eb60cca941c323080545368a68086a50302cc40f47bd89be0bac3de527f8172055a93cc5cb0bae14aa93ac32706461212934c54d0a96114a8aec35501e24572933c6bf0b5b16b42635259830205fc1265253825a04c4012524f8852129422a524b83de094a924c321064a0fa2921c5d50b9214aa920c6670cda14aa915c4e909d63172911c4cf23d9485e17884e70d72176c1de86dd226344c41f45215899e47b486184f4a41f133c8f690c309ed481e27c80fd240b1d0c3e652038b160d6c1d44201818a05820fec201056e07f28dac261236947b616c80b102ad472e17e830b0e1d47267ff8dff06de40728e3c38106fe38628ddd0071bde0e3480a51b5835a0942838c2f10db13d06273907084ab187c128c255059a094236dc4cb1e821b6a8d6c5db07d146a60d682aea34f1be48c7c60f06121bba892c4db224906f62bd81bca31b079c3f6517385ca43228aac0730375452e90e8400a28f1e2c84b82aaa25b0f1405451298a9e06727bcc1111ef1449638190c8a23f146c8d6510989a21b22875c3d7096a13c2874c6eb055542260f381fea0e717142688186a0e30bc4864506f89a21b6a834c1af0049417e2fa86e6a09f1b341105031836e45e280bc6870d1a3e6e2ec85cd0a553c8e2768f9a8fd7202c31684b51e461faa7a5c2ef1e953fb60c682929f8317dc3734fab84f60a5a7d4c1b305511df626083ec87a31df41e84f4b89b63d2a7d3c57703793e8683f86e69f3f0a047cec42d021d3d2e37f8f4a9f3719ec3724f9985ba13542da86c89f1b06347c28f878d9a087a7c2c18d05293e0e21484849ef70d7c2954f798cc20a5a7a9c07300493d362fb880a8e6f144c39b4f4b8bba43227a0c8070f4a13c2405c80b0dcd3c8e3cf83d69e3b0b4410f4f15859a087a76fc5c515653b5621b84c69d930f4c3d1874c8f6b1ed440a477d8efa201a763c8050f460f5a741c21d03da17a270dc4571ba3114c6dec04d227d1f2e2a586730e6f14842f44731835a093202bc0570e62019c0328dbc8e63015c6e880631b81015e02b805900b63c8a395c54900820672284c39f24a5112e2a2844a80e301c4844410982120a1a081c0730a11000e0818e1b027a000c7a0444b8ad618e42cd400382c6000a21cc073087102ee1aa81348007000c76a81031c363b1c02a8edf202e00bc22580870e561cc4764814f02b23a0c04d80bb0796413a001ced50206386c76380551dbe405c017844b010e1cac8638ec90006012c7a940039daa040c70d8ec700aa3b7c80b802f0896021c39590c71d92000c39b8fab23f60a4429e907080073b540818e1b1d8e015476f9017005e112c04387290eba1cac8638ec900063f042f78f410f9647ea225cec70206112c70d4ed59dbe405c0818ed51c353b7e7648edf088e417a786c7770ece07fa76fc1030292386a764c1031e9a386a74cc04703391cde2a087369c7b195c1434d89837e424c0e0472d8096154c148819e8007000c7f64241a42a1caa070c1f305ad000e00185771d8e038483491c7039a18ec03d90310e5a090439587551002040c70d852d0a923eac016818a8e5b040c70d836706de3c542ce40e19d8e040c70d80e11b1209060818e1b00aa09047d5802d010e112e07b904e8483000c12085770206386c0e281bf00ee04f47a040e1800609042bb81031c363b1c02a87292276112c7d581c501c1112e0818e1b005a1cac3aa8f8120e244b478684491dbd03860df807b20620dec88b4003a0de112c83480030c52413a001ce3d20be000c39687d91d31000e7648f410206386c001805501c1000e7648f411e3a040c70d80031d0600a404380f301c138f62258e3c9d333c74837844b20d2156c2c491f71d313c7622590690206362470d447188e2131a001c44b20d2040c70d80031b130e3482740e182c63b1a001c44b20d203847d58535000641bc2ad904f0c5216243eb87fb8eaa062a38ece4923f503860818e1b1e9a3fb46c4820f23d2) (q (ReplayFast.packedGroup 6 0x46c8ac541d843e0b5c35e8f9aa8374c142e692eea833078c0ed916780da459a283c06d0a0d1c7601d871c9f5304bc7d454178cea17d4371541589da3f02a09c11d22b14c962729324a8230c1c84853058bb24c12a07c25d03d2437e18390dea81b030c10e540b82660ab2a04d09d05a20a4a9a3c4e1268d4cde182868f266d501e26883cd0d9150168958484a703423c3a581112701500e01f8292a74f0c2c9d3540184fa041c14953ffa59247b45b650df8c22437a317c6e30d4e18ba9fec18d04ce0882889c61b22254fee2a7829aa7f3103c63c53f785260b5c0c281e503f14fd636e924103e24e429bcd37909094fce1e186130b654fc61aa83aaa7df16bc9a653eda136025a9f5c19305254fa62da86cd03f6061414a53ab8612186c127857b26914e9e9d593a726914f9e3668298a7cb0b3411253e38c1a1bba9f0c5db0e314f7e26e9322a7bb30dc98d8a7ca7b70d5420052f185960b4497853778c224dda9ecc4bb09820fba9ebc18505314f560c1938ea7a72c648848b0aa7a302ac96953958c3e4e529e7c6bf03da0b5a9e6c5f50c914f2e2de81e703f54e260649388a7730b9c16b8293032e45629dac6611f094eb6596931d14b54e1e07693aca5eb47e41de80ed25e9442e26a86c8a02f09f48484f7389aa0b749e3815481d703ac88544fb97c2318c80b84fb1ee54c2e34782ac89f74ee4182827b16b6246c48f86bb17564634627860d23f20ef49a480ed01ce0fec3468687276a49e415481731d7e0ba427284fb245a07149854f7398c62f8480b86bb06164e1c3078f7322254f2608e8200a70f0c2c5ad86bb17564634627860d077a4d241fd835706aa1a642898521270e05ca80bcc17123e183480b9348a78f42a43a553c58ed61d329e1c43d052d4f06270909aa77f0894321821ca77b01dc0df53b5869a49e419c937aa02f0c1413d86bb05ce428416b901703da4d142c881990aad13ee9da84faa777045c08e80249ee7457407892f723f20ffc2008173097a0d641748121026a05840068f72a773183c9dc534f89ba4d3a9dcd2a11ec209ec18480f125ee0ffc153812f025605cc1e2825705d24dcc0c093b7804a04740cd8292a76b1644324516f85d245ba9d9c2e705a20a2410e4e4986ce1444858852d0a9e0cdc72453b18ce214aa9d7c12102e54eb60738024a75745943f1807325854ea618286f0a74f040c3f193a580ee05a29d1c1e505ad4e8616882c70e654e7e16882c705294e76075939d02d14a0e1929282a73b094c12882d1058e4e6e3e88296a73309fc32f5397852a0a5c025819c9c933dbc7e58edb007639229cac309269207a407892f721ca422c12b539385ce0484270816104320a629c8c3c30b654e3e13e8024a71b09fc295538b89ba0cd4994845289f7139427d9386a5a30b6c26a92d126394e262728160a70f0ba427290a1213614ac13f8659270b0b5c1df84c6a7074abc14d53818cc20a6a9a2c68d26894dfe0f78024a6fb06bc0758250851f0ef41fd835706aa1aec263830b051e1bc29bdc4dd07d14de626083faa6ef03c48fc5375849e4da4129537385d209ec9b743bf877e0f040f94f73819e45b47b98168a6e307bc12b536f86121aec34686870e654db602483b28e67428439982d6a6d7011c749536980e6070280bc60d060a405c378536784fa045c7ce536584fe0b5a2abc33b0ce2155a9b1c5130a1e1a6298ad31505351d5e3ee8756a6c30b5c85081ed0a554a8619292a0a6bf01dc3f1535d96164b2451a535ba13645629acc01b02694d5e32c852aa6ab01a4961535381ea08ca9a8c0f51cb54b1608e92c4a69f0cd41f4534d814607ca993c4dd264d4d2e2528f82a6930c2c3785347824205829a2c6870a554d0e26e932ca68310ac229530d8b8a4c3299fc0b501f94cf60f68f70a6771d2c088866108b14ce62cb82610c914cde30686f0a66b0324747533386060b5a998c267031a4b74149532f83da16ca746c0471d194cb619a924489f70cd427d532b85ce063413392dd05354ca626083e8a64f05cc992c2e7024203240b051098b764422991c0ab24594c860ca81e2a63f07bc398531d89aa47b298dc7ab09aa42a48f6531982420a6298bc27b1f094c561688224a6270a2411253118b7a3fba987c221044a07a4139530d816a07fa985c15905254c2630186090a55026613d8098a60f06340f1530585ce09740cc81e9043d1816302860b0a553d3617b8f4c9e9f1adc7a7526586da499295bc373256d4aa62af92a89eeb0dcc7ba41a586fe06927e0c2f71f8149561de92549eff016c7bf4f8585ce3e12072c04501c900ae02c802a884f0c7c213427982f609e21ddc31d07751c6e18e871aa6070b6493f52d985ba4b62980c4d924593b6e01d8edaa56715cc959459d839a1672839c2db20e54bfe23c80608f7f01943df477f809e1dfa892c2e5224941c627390708e570754395523b874a48ea84bc07b212d4bf6265840b09ed49fe269927ea5f7047c0b04f7985ba13543a0908102aa3de43a55179835a45e297cc3050dd94b2626992c8a5ef0c1c0788168a5eb0fec26392f38af211ec1b25255a4aa0faa977d2ef0a561af413f9090a5e309f47a952ef8362182c85752ed8df64342975c71121a54ba627484cf09e94b9e0998826a5cb1364282508d84f60b9c849908d05254b8e27a90ff0dc9) (ReplayFast.packedGroup 6 0x9ec3378f849fb7038c17388a104ca0bf418b86f7031a3fa435c90a1274a178c2e885e70d9a3e149cf829904fe427402291f50026007c2959375283a2e7c61d8c37185217dc2078fdaa74b038c4508265031a19bc96d537583b607642c7808e9fd31c042ee8f159e2a0c5a450c0e30d7222848498fe8a58f049c97b4fe981c6228417d825b0d7242440c192c71fd2092c2bb93a503813fa617382fb04b60c5c35c901703d20f6c9ba851d1fd14ee6173819728193fa60758197043a087c063919f27cd3aae17381972859228607188a11bc31bdc3de48a181c6507c38082fd062a2c7456782f7163217dc45180e30d720b9c574827b05ae4f3c0f288a11bc2068ca0e9409045e3fa43b988130d4e1b8a6f0c2e704f60b5c155934b02c604ac099812f277211348ac8de11d5601140798e54914309ec45094032695507e3de80e2a83b15dc310541b8dde1bb43099344a8270b9c33685e30dad50262b89450a7572ab42fb8a5aa72302cc0a95381817a02a29b4c2dd25914b4e16e908ea1c70d5c20040e3a1c6038c1818c16a1c70bf407143e79f364e4429540e387ce438c07192d3035a2bda969c3e7182d438e07181e928560f9c071825915ed3626078825687cf0b9c071825b062e4b4c0bf81e9283a05ac6c4818d07ce087c43a941b21c61c1a6c4c2e701c6096c18b92d3284e07a435d93ab212636249b4807725854d561b68df0a69709ec15452d381c6096c963c1e9285546f603593549ddf0b749c04e27881e0f5a3a2c0ab2875141e6f18eef026e3ca20d9c2dd09aa4b4a0c3c809030d038e3a282e701c6247c48d92c726960634713827b03660a4c0b9811d0a0d389e0718745258e4d2c0c691bd1c4d4d2ea1a944d04f6246c48f81bf0af6504c15652c781c6305c13d82a91236247ca1b51bda812246c48f81732362141e0c682e70a0d45ae9c381688aaf4d2c34c4507a83e427416892c681c750743a282e728720f9c0c680e302fe05ac43a850704f606d47c293cf0aae078c8de94248aaf0b9c1f3817f031a09ec1498f85036a06cc0e79409011e155c0b48449054e3faa2abc2e704f64f3c0b5887502c60ab4329852b0a96155a283c18d0a0e389e0f18571289a439a283ce9702fe01b42838401281221d40c682e71c4e0a4c43a8ea782364e1a713c2d104fa45ac84e4da79b4e389c07c8ea6a8a346f42cd544f8c7210028dec2e72379513603993a4a88b369c6cd80f51bb550e6071943504f650e407182e7286a09ec75f807702c604ac0df851d0aee484c9dc82d7024645629e8c3bd0805484e2628402914301b4a2243e7831a0b9c16e83e71f0a0a4c33081110e9642a484743e789aa0b7416892dd213a16d49e840e38e8a22840c681d92812076c173831702d6484c1f38f8505264f3c2a280e30032005c03492c30cd21c1c9e9c58d0a55038e2a282e70e8a0f9c9e7808f0b2e163c38386bb2142038a1f3c18305a20b4c13e92dd213a18fc38392c300d202748ad802507ce426a909c745031a0764a0481db05ce01ac0b1808f073e16542cb858f0e0e1aec85092131f0a0a4c9e780e38cd2038a909d2dd07fa17cc90948a1959e2ba43a2941d04f60aa4155816b025604cc09782e704f64f3c18b88a3114228d45898f79101e510c58e86bb0df64d1416b93b927a606642f29159008a0882a25c56d0de151261aa83faa88b0b9c9069201011a065c149943d85a20872a04c18d05ce00fc01e9408a37b06642a28294a11b0b5c26280a88e8b50f43a291bd211a5114a0e54478af601cc0df5445959e09a458c81a305ce0c540b58a35288a2c749708f7d211610e4961544584f60bdc2fb8f79101e1dc47e0823509da035c9738b12a87b1d148469434a17715b434a4fa3a5b241e407d4745a37a09a4846941d287a09ec15582a9024e04bc0958133062a05ac3a240e381c614aa3a2c2e704f64f3c0fa88a311422b3c5898a3509324f4c7bc83c7101e1d14a218b1d0d764d1416b93b9033245640888295009a052c2249011010a42ec7d1544385ee3c8aa20c6a308d94f4e16e814f26ba42a49e9428985120b5aa1fc3b507ad50f68468ae8a8070b9c0359403011950ee3a792d8a8730ab42bd81bf00e605a2a1bc12f282704aca098172a807065ca015435837645549d2541385ce4b148ac802505ae02f4262816301514b161738197023a0a4a8decaf7211b504c132826718be2eac48f818d05ce4234631870d0bee305c13d81b3036a0a4c9e786211b2205cc96282d6a11b09940e582670d764e9c13d908d1f0a1c449708f7d1f1646f462b8449093250be79e813d1c21504e132891f04ce0634173942f04f60aa47c28fa905261c44095813318ae112424c8d7905ae504c0b9541f8186507aa19d401286301ac09a542f84ca305aa16c03d043950ae078824c8dd30aac33a86e8a43301ac90c5429801a04d2a0ed41d1635509e0f490df0e0d507e1738159017a4e3c149541d831a3184132896712c60b9c17e8317187209ec7c293cf283e1c1ca0e81d903c606d42c99424a83b258c4b3941d0e0d507e4b1896705fa0b9c13d93cf031a3e14132941f03b2078c0da8545284b19a429554239ca237740798ea8a83f0b9c13d86bb05ae259c7d4818d052600fca0f54219fc63f7c3128fe0a83b09ec7d4818d05ce0a4c01f808f0b2e076c0da941d283f))) (q (ReplayFast.packedGroup 6 0x61402583bf27961d9c3b587af100a1b2436284c9095a12bc9c2843d08522a9424c8771014646040f985ab07dd1dc69618127288108b65248aaf155a16f416d81e715620bdc2fb82fd045a08cc3b887732102204ca2a86c8845b17dc0f380d7045a41fca0a8a7d28a22a92116c5bd0ece1fa499641f9a86a0bf43e98a5b15620b7c55780e31492079c33e896114fa09ec14a81850fda2a741de82f703ce07e440787711e4608b455281a3193704cc9a541f985b61da40fc81fb190702ac2da910492c30bf43e982df14b6038c52481e7155e21d4438867d01ae05a445e827b025e04ac14a829700961fb454e91f9190618dc95148bd8fa629f2450c5b51d1d1f4e0b9867d01c60b7c4508c9b1142258416f867d117a02c40f387d304f62ef245ec4d505ba258445082df0cfa038c5be93ab04f60be414a82970096044445e908f17021d4435d880921dd4eae071896127b943be88486c905ae2db42da83bf09ba10f41f7809f0195258645082df0cfa038c4b08c9b96fe509c0f3944b1779234e16c87490ece054446981f8977b0b6414a8297030a04445de496191420b7c0a6867d0d6a0b7464d80b103ce4c743a4874d0ed607e40c2829504ee0b2c13d877718761beca1d826b12c1326e45082df0cfa038c5e4827b05f20a5414b804b117a2e04a1d826b158122f616e8111211e1d2483f80e3117622f417b8f2316ea3a9ca284bc981c62d323e9c1e701624c743a6876b0fa630da5e3d41525762dd25ded43902a125860a686b505ba235405881e7263a1d243a6876b03f2061414a82770eee4f8c61d48d581c62b02469c11127ad228616f867d01c62f1c46988d5165a4eb416d80b10e921d3483f876b11420bf44b086fb17922e7c13d8295052e0614025811b03f20aec7918bbd026645aa641d387004a0f0426e92e707fa45ac1f48335228d31de1f48bc5809246024b0c2fd05be0c5c1358ace91432f1c596931b178919f60b9866f0cf91c9e13d940a8e2f505453e92e7154919f633080e3286e326c450867d155e29240f39073153a29245578aad0b7a079c16d82df0d7619841de86c5100a1dac3e993cb01560614338866909ba4aec263843f08760a4c1f7827b0bd642c428c8699269119f6a1b88a1193643bc9d58c97016219f416c81e70d764ffc38b874d23da4c0c0a884c919060ef495d84c7191e10dc24c83151d5204e40b18f268e2f1cfc3b580fd03fe105420785b518ee4d0c641467d992e25944b080b105b2079c16f82fd0d76035c06d80d902d2049c9ff831527ee1d9c3b687af0e9e1c9c8f6930302a2132425684af1906045408983bd25761c5c38984c7191e1e343c0843708761264236846b1f8e19f47bf832d289b105408053f783fe16fc64183bd09ba131c21f93f7289709ec61c53ff85fa0b7c35d90a112ce3df497086130c32194c9d853ab99365134877c0e316fe43bc07182dd0d7619843a588070e9e4b649ff80ab077a1374263843b07d5460e2c3863091430bf44508c9ba86e1984071918319362abc5248ab127562ab416d81e705ee16f436287ff100a1dbc3b5872504664cb63e980f50c59326ea1b918305fa512c0f380b128ae326c64b82f70bee5164119876f26595166a2b8c9b286e460c17e944b0162038c06b870728b20ef426e91f918724b9c647844d093219ec8318d971da9516664b80d10a22320c2df8e84a8af0bf4a1b9183289a512e33080e316fe22f445d90ef17022df416e82f70bee1d2c3ff880720fe1d3ca0a86e327fe2dd433a92bb0ce219a416986bf0e0e14ac6c8857705562d328c1d43705fa1984071944b155e292455882db03ce0bdc8398a9d230651641de816328b6515c1fd545b90ea21c4338866914fa09ec15685790d2614ac35f92baa8b319840718a4903ce41cc54e82f705b647e4a2bc5f504661dc43b9908110261b1ca2ac4ad0dcd460e33081e720e62a7443a887101ae47e43388669261141ce16d907323064c32a26c661278d512ea26826b286e512c33093c7163551460998168a89b50dca2580b105b20bf416f8661278e258c4b38c9b05ee513406b816328a24c0c0a88c83022219c43349309163630e413d934b052606d40e492790c91514e2bc8694a8a3079c3a4874d0ede1cfc3b5822d01f607e40d1807f030a076458d544d8cc24f1c4b389630ce219a498491f919064c0c3a48c3920fe4b9c7918c8ea897038c5bf90ef17020bdc16e80e3117622f4330874b0ffe201c83f874f1e464b649ff8b7501560ef426e86710cd20fb4984927906be0fea61dc2f718754cb616c873b0e921d9c07e91ed2592422420a84c9190616d49968c76a78f4f1c98e543b85fe1bec18b5439a78a07e2a1bc66101c650da9eed3dd1699061e3a881869f4702c47d15437978e296c9e393aca86b0bfc450542b898a02941e180e0a84f2dfc0588aaea83f0ffc304852b24f250362a883e8a813130c25f845491431bec9f140e381c60b9c45084e728124e4c36e54098cde038aa01c56b289522864508172a7cf4ff49d2c04522bd1fae20782f70bee1faa9bac05903514d6e90e84029fd304bc095935a8fe30d5424247438e861fc43184fdb8d724b847be857327d9228607182e7114209940c68fdb05f607a418b8f8d213a087c13f85e30bce1b3414c919f23ea094c126801f25293f6e07188a11fb6) (q (ReplayFast.packedGroup 6 0x28c1a6826304be05ac46a8a35163108ee35d823b1ef9323e839852a987330e460b4c6181e20ef430f83fe98bf07bc05f92509873028c1a6825f15d128d698d8a34979315242a2829896eb0d54a024b5b81e218441284af7a29609423b9c5210a321a62305c33521ad0d365ba834d18c1056e305827b123e0c041748297023a045c0ad81590c1e14549cb917902c61cc416a909a8c1f009407581ef2119182e180817f24b2058c9a5434d8c162dd45e480a3060209ec17480e316b60d3435d867d05ae1dcc0f2860f0fda317c38885bd1efa3f9c7f78e490955183e13d80a30c1e432c57b491f825e40c21a6c91b123e0c0413d82e90e1634dc16b8af703de45e43d6880b0699066e0cd829897932dd460b42478dd6091a5d5c1ef22592e060c0817f049d2dd60b5860a963b0f0c87d4ac185d24d1c0908b7c955f0a4c558819c955b03ac126912d20d1240e2a785ea8fd306c4128460b82e6028c07182df05f60c5c560890304f6182ca138aaf155a2c7458d87e9035a45e435e82ab026646da58ec661175643bc0d690e90e0d2ab605182df05f6240c13d860b155e259c560831701c62c745568c970e0e19f49a48c8f26de1264558854b0a8a1124a104aad8c16028c17d890305be09ec0718ac1155e2c74877831690eb1afc8ef460b920609ec05182fb05be0c5c30588750e0e1aec37582d7048f091c15548758c16240c13d8ac101460bec16f831701c61c1c35d867d26922ab414b8295163a4e740258875211d2ab613d80a30cc22ab49e385bd10ea2a949b784991562152c2248fe0963b0a5c14a804b01621fa416a8cc12302094a305cac10c16240e4818c3894fb185c30e852a9207240c07193dc920730e4051861115822dd45c08a7d05be50ec05182fb01c64f1c4818b1d1f5246025c0cac10cc24f1c53e4b759582028c53e92d10b8a4ddc5854b1d8cc202c49688cc10b6a1fa413f86490b1a1a543518e589583028c0718bc916ea2c745604b7f825e0d325bac0a305be038c5248b7f179209ec7bc880f28762dd45c0516f81e24bdc7ce807704992c7617d827b035a0aac8bc82df062e1c1c3758b1382c60942305c2df01460bec18b86fb04f643bc14b8295009605f48b785f50c162c4c40581ad22f20aac0b181330e621a4c16a8527211d2c4e13d8b1d114628d47bc811b101e03ac3dc9451162545be13d90cb1146046c0758251249606dc01250ef8cc22eac0d6917921960aac099924c96eb23548bc90cb026617d43dc8b74a19745e4858c1632369423e17d82df21420a5c16b811b26fd240e17d82df24b2094c92582d1273e0a5c0258ae926fa240c012810702d141ce35e93649f5301140238298955b325c9e38aac97572eac58d4f9d84a609342bb81c09ef7137487d4b6d98ae29240598b6c9d330c2c37892c31cab12042004da7a88a369c07980f71c9d326606b9450990b139c7a08fdb0b4e3df2631c4e30e32173c7ed4c57816245d2627d1bd011d30ee27282e927912f1e9a486bb25e92ef63a091ec97574f1c51a47738932315a33ec30b02664c2a27dc42908b6115c25291e28147028c27d87730cf92cb605a8e508f6b1ed423447ad85d204749f5467d8cfa305a3b9c27b0cde45ba27dc4fb0ee6028c0b5871089f72cb43b987ad17561dcc59686fb0dbe028c27d86fb177a079c3f686230d7618349a490cb09ca4bd25dec0e316b52eae3b98b2d0df62eaa5cfc3ff08020f0c7bd4b7d95623a641494b2d81461dcc54ec16b0e151dce05182e90ee61aec54e84e71e820c2c7be90a10b4e3f6a558c2930aa60a5a54ec77301c619f40518a9d1efa09c45ad8ab12162152c2a79318956331849888c5e953b4b7c3b9c7bd0ee5296e20083fb02ce50aa4b0c3c508051dce051867d0ee645bc13d8c16902701e409a47738cfa318c33e8c6101c6028c33e877316b625841388c5f0b7a204c2a58fee92c319840f3907305d2247c48d8c4f09ca0ef489788bd268e058c0ac80c511a74e1c13e8f9c917b0ef41ff8603283d204e2de85f71fde42c47f8480b86063ea23b9c67d17551dc62da922c8e2f09ec999467d82d6028a259c2950a9e4e5a0fcc1db03c601b487340a382e612cc52d80e3149207e417586b90cfa1dc438086f7155a2ac43b986dd014602ac05a8a9d077a29f413d8297087a0faa051c2fd014609ec53e40a38b6a296c524829505ae06142d581f303fa028c3b3907f0e2d1dce26484e3153a02d42df87ea8e6b0bf418b46c589c61b12259c4b302e51b162ed86dc896705340fc82eb0cfa1b1445e87710dee1cd416c80b103ce234c5de827704f630ec3bb86b7096632648f6874d0ed642242da85bf0dba138c642473583f21dc437b80e30d8a22f417586b90cfa2df45c08b2d0dba16d44b08b6d0b9e1cd42da82fd0bee0bdc5a6827b05ae07940f980a328a22f1c5ba881309da1dcc9a9880a8e6b038c5be81f90dee2e042fb82eb0d7219f418a82fd169a09ec16b87351cae395435192b31cb125862698960965b2df427180d116da103c05983151c9d258605987ea917b07e40718b2d0cfa0bac05886b905fa1fa413d8b9e8fd34e8c5de47d38d724aea3b8c7bd03f11b160fc83bf8e021ef2116d3c503fd07e60b987d3155e038c52482db14b6079c33e82df03f22ab42de822d0d760bfc3f68a9d117a09ec14a829705ae) (ReplayFast.packedGroup 6 0x29b653692d9180d2f5600d800d019908ce1198bd5045d463e17085dd0e02302626f90c897ab028c3178bd48e7717d4370462f84b207a40788730856f0d541d8423782fa05fc0ed423382e6028c56e822f014608dc5368bd505c2099417e86b921423a8438080a318122e4460285f705ee42e45fa84d30166103c31792c927220adc0a182330e7604028bac18f018e0882317c7490e9a41fc392862ea2df0fdc87d50b98d72138c1de84c7213617f42f3842d0876429c85c423781462f540518b9118120bdc5368c0705ba135435a814d11ce23ac11782e104ca0bf48b7917517ea4b243a4875120fe1dbc4048f230d922ff42da94510266035c07382370eee0794111821f031e03328bac8e711d6177c26e83bd245a0fa406380c1214e0cd45bf8015050210b45f5808f098e043c04284a1088e32b28b7c22f04ca0b848a5c7071d41444e01e80cca14f031c0608b7f22d50afe287862084ef0a041564237857e09dc9e782a9055a068c0da8689046e3e6c29585f50b261922117c22f214d32662fa8256845f05cc051822f14d9193e4078f22845f30dc327822f1932097c05887010146444c0688c0517ea103c72751138dee1ae405184e317aa43be1de84c701e2097c17d81ad21d2514412886590c3a1a4a786c6530d293266327822f05ca028c56e825f1d422f5262bc25f04a12cf62b7852a959f138c2ed922c8dd31bcc96f444da0fe3f02117c1730c9e0b9411786b905fa428437b8f7d25c215cc30984df27d910de84493c524fd08be0518b3d014629b416c864f05ca08bc38093e118ae0bf418b826b159e4d740f390ee845f028c536908d0c9e028c11786e905fa0b9405882d90d72028c6028c09172217dc0f382330e921d9c96491ed03fe2fd426485b5077a4aec26386dd17fa10dc24c867b1fc611347f242338bee41fc3b79415046632645fe422f814608bc374cc0905ee2e42117c31501620b640a682e505fa028c6028c09172217dc35b81e7222607fc78687670eda09dc83f876f0e9e08bc8f681a3095a1ba2889c5b50b7e1c645fa50ef8e9a1dac0ff85b509be45ca123c2d1048d435e05588a08c9f193c0b94c77885a10ac143424984924fba327c0a3180e30dc327908c9633028c536464f814629b485380a3263a1d243a8907f1012193c968906f0b6a2c6437d8c0917ea137463b9377172131dea218bfd077a48b463b92e68c9f429c17e80a321ae2c641358317058a2e44405931d0e9a1dac05882db0146079c327930d0b2e2fd45f580851f46035c0b492e7228e17ca874c25f219543860d1822ea1af0bf486b464f83ce193c0ff50cb835a117486591a8a1af097c18b82c5058e45e4865c1630e61429e0518b3c8c9f16d4327508d81462f52818c6fb231d0a7e14f824c846b17d43dc419f808e15240cf4231846a0aec1184edb8a920882724c5b507e130e631d8f7c986f028c56e4b6d85ba13543a0908116d930a601f8124982f4da4854910896db4b6485386c8969b07a4183916e9633028c5368b3d263630123b0c04f0ec12ba613182fb062d2ab62a286728da30bec12d83168d9f003400a808c830f135416e818725b1183e00e800f019908e6193832108a5038e02380450525028e11c82eb0d72028c36884e7060e42840718aad04f6202c8bc82d70f5a04ac0f7909b0049056e18390e0823b41a4a1480ce81c740c4368823905d61ae405186cf060e428427380e3155a09ec387909b15d21b740ad8161023a045c5b6860f025e4b0a574c6b909ce426c175830704f621d4850866d24824dcc8894aad8d9e305a0adc1592705038e81882390da2139c17580a301c603c4308908d0dba190c0ad8af68da305cc367c0a304723b6c051823901c61b4436744b385d612cc36e46d18da20c543de47339d6a39b40798dfc8da309ec48f82eb05f621d435c90a10e662ab43689179035a2c62556c2eb002249044b1c29700960a52399c27b03724d2c15581630ae60942368c2eb04f619bc2598b1a8d9f05ac5749031062a08e44b180a305f6038c367873305a209fc13e8b4d0da22ab25b6d09b01d52ab617586b9214203c4126825321364a542f081950a86034414c81e3007e2ab25a6c2eb0dba138c0688b6d186e2d3472985bf18511cce367823901460bec17586b901c60a540ca8b1b0da2392439983bd0fd310ac26346cf8472028c17d86cd0d9e1fa416882eb0d72428484d8c388fd308e4367866d0cce0bac35c80a30e674284078909b0fd21cca847c159255e0a62846c66f047141a60098009019d40c63de82389db71bdc8694e4990ea0a540ca85ec992f007c00880ca98730bac36e866d0cce29f412781b127e91fa653e87e896370bac3378a3589be1b724b3c03d2581258e1df823891ab13741f784c108b50d361b38eda84774d6c12b4239814630e413d830111aa08ec0b982e910ea259c4b1834d123e28d435d823905ae4d2c15581ef02564edc9a24a35814630e413d891f060223540b982e9146a06b48bc87ad16330aac0b1813302562c6251acc3904f623540b980e31581235611d80a3069a097c58d423b91aa47340518c3904f6247c46a8301069a05cc51a81ad22f209843d682ab02c604cc095871104762c6658c85290a3e1a4a58ccb190d26149c9bf9072963314742b99371004928d646a8c3901c609ec560817291ab))))) (q (q (q (ReplayFast.packedGroup 6 0x4e14307820d26e54e1693b88d3067a014293bc17d03024efa028c123032e01424c6d429270a10344c6508f8e1605cc175866f211e4d1a793c4ef051e3a9c0b18f269d4f190c18a948297934ffc75381e294b7058c07680f1051e13bc322863f25422c6c38582df28be523c5e48a5b271a4ffc2c688d30246064c14981d904f6439a52dc16b05be4a840b180e70736296c1fd8f1d098213141109277032e4eaa9c6d38d23852f2628b941f17914e362cf91190ade471252dd2a101da039c078839b0b16164452d938d27a9517e95083bd26f6517c1a193ff11a53c7606681971e3a038a753c19311a73a9c469548f82c61914793c49f1e4d52362169276a917133c2658980a88b09fca22547186ae15fa4efd47113bd52261c38ffca90f1c2ca42c5dd1635520e58d870aa90320dc2028832a8ff3de43e1547d89d613daa3dc3270a4e147434a848aa8f337f479a81371df951de0c0821e940b283c2028a04a8eb51cc6fe5421a6061d043a887c3101213e4837840528414fae2098b05145e4b4455d5155a2aa10747aa4961a7d625844cb5473827a3cd2a38c40513c151be2c690e6a8db15142a48294a6cf3f547e393671bba39441e580f913f551ae2719465178a0fb2a34ca8f18aa02cc4fc5467a1821b1a9d5c2e701da0bf48ac93aaa7974f2ca3384eb09ea48543e18f7916e1519e64593c716e54e36007801114b641dc9c652e389d64b8a9c2d38515c9519627183e8a537144c94d4f279e4e04f46ee546389ca0fa29ffc17d27fd51863c38298a8bf0ef49bd91f107f549de13e9276a8bb516c2f880250ce2046c22d545b8a2e14942f852918a1e4a42a2cd08b04a1515e110821f22be0b4407154418f0e5102a2ac0e3019951463388294a897133426784cb154151163349110a88311541488452a87349a42f8543787660cd419d85f0a857151c2294ed588823b52a14d207131a02cc05a8a24a84f1034620542194061034637541f82463a9aa05d279001e46029b0c2e726c14ffe0bf81d8a7ef1d0498153f5a03640dc1bd8dfca71f05f42a785f105ce082c0cb938ea7df0b2c161829aa39b0c1434391cca47f1aec13d923ea7db058c08753eb882610144cc53dd8ab616229e9c2d1058e0a6a23dc47b1ea14f2e20693851fb20f3c7e2428f851e1bec9e4c4ef02e54f160598a42a76f0e541cd845b0c9219c42f853b1899a132c62953ad85d24eae850938fa71e0b5a9d1c22b1fc54e762ef9334a71312f41fd5385881a481a9b9d0731f354d9e7ea8ddd07023f1a8b0ce5103ee3d8a4b0c40d15fd0a3e174860d0d7613bc185934921420a3c9b39373024213849c4909b11a64b0c4b09363270a45841a3878b08aa13042015161a1c6100434c88130cd245829c2c4ab21c60ffc200869909820e54334845aa70737740a18eea91a7058c4695373851e0ba435d830b214218349a4827b0d0e1a3416b93cf26e54dfe7938ddd026e3baa9b9c2e902424d1c270820921364ec414d53718f4a13e29b3d2fb051d4d6e24e808508260e42147c2e90d760c2c850860d051e09ec16b936701e24bdc0f7928326b62dfa9b3c2e90d760c2c147827b0c1a428437986fb26fe4dc49ad936726e64b0a9bfc2e90d760c2c30690a1187613948fc909b26cf058c9b39386a6e7482c5bf535b8f5a2b0272ac4e908d10a3e306934905d21aec18590a1051e318407892f725064dcc97b80f10c1a4d2400680091caa04d2147c60d26b613941478bc6a6e725849ac80cf268d2586240896124a54d660099358a6b71bec379935aa6e324ac46688b3122a4634417536f8a4e147434c535b9732306c4ee8c13231a2d128c1c4072305318e1858c62889b11348444437817216fc21b517ba6b605a2226c44d0ecd442e400856b22f5195e16e874121024b6488580ab0cad4d967e090a322114d762a98672a6b70a8c16b535781e639da9a9c54303b5321618586bb05e24284642531186f64672151c2a326214cce01e915aa65b426c9ab84c6a6330fe41d44c638d764284631531182164c3632d8286a6170bb49c452fb89c20bb406192fa9f6708ac7d952f582664bda965c21504e14ace21784c6a547138487d5069a0d247ba8a0c57922812d6e0d6826116b549fe3d7846aa4b3102408041f98a1e153c0fc50a7878617b20d1c1a302d6028c5f0508d85de4b2a61bc2ef05ad301e0c881da97eb164c9e94b198a9e17a2119c3050462184c378422f86161aec8508b192191068e0b9822f034608cc5c8c1e904b6056a0d1c1a3046608bc26f82e105fe1aec85086f722e62c662e88fda834730dc0d1908c94db137426383df08b5195e2da822088bb195c33941a383462c62118c52b268a186437841a384660bfc11782e104ca3a8437d86bb0146428460388eb1722301416e84d5182e2fd426e90a705a207b492c880b24fe031c11085b50bca442c9a287ff100e4d2422e876f0e9e17d40d18a6d210603d4118527f83d6137435d8025085a4752853c0a3182e2fd447582e105fe1aec85082d70506429c2e985e50a564d1430c9348a14f0bfc17086bb05ae0a0405188eb2142429c1114c1785ba305a92cc1ed05a21aec0c8818f268a3fa415651df808a049232ec65d08620a1a119c233186d473614182aa8cbf09640d68301215d10ce219865ea36b378c72d80f91fb931e663c80b31549) (ReplayFast.packedGroup 6 0x4fae30483faa797133c793948b27d60d5c4bf84112796261a9f5d3eb099e205c40d8f27291613243f4897f0822261c2ed9245068250042fe8665068950061de946b07fd1fa61de86b9102e206c3f453eba916133c1de8f270d72205c40d84c90aea180c4c3841112fe1fa619a92450bc2173c3f4852a8c070ef435c85db0c06491489183410d8a4c24162932d22214f2e2ed8b1b12f13dc62e78f70a787178433586dca77f13a424884f4a76f19ec237508ba88e422a9c8c2f725c549962699390a28f016c9324037806e3e025d5c0e9175510ce1428432844f11141134f5397023d4a7c6c2e71f19435626690d480f301e48a353ab82460a4a9d1c2f715914d36275934d09e94e5e23b8590a71f37a41bf8e089f5f3aa49d18faea71b0b6c363537385b2055a753c2d91d4d4d9e9818b44a64341fca215283888a0a5a847d0a920dd41f63a092d901560b9c11182d11ef137467bc92d905a241f254ecb8726d2293a4cbd3ff0b3d207e26283fe8b2301e41b243e78026002406543af8afa14aa0e1c45708aa19c4028c049068d0086028828f09de00840e186350c7a0ebc1f3948505ce2f2438582fd02d205ac25584770be60ff42c88325078a37421f3c3af038618f431c86350042014414784ef290a1c2c0b5881f07fa0eb41928445088e0f9a40fc2e717920c8c1f9839526f616440cc93090d7a09fc334805d052d0f9e1738bc925b60a5c0cc8a9c875f070c31e8639004201441d79307093e265a1d7c1c30c7a00841738635179218e41d983b1075e0fcc19d93090d7a09fc33493c2868b14ac0f683e683870144010828f09de070c1a2881f080137460cb9252903f521c17e816908ee12aa1a2c1c300a247e401082e7051e13bca42870b05fa0d122c8c2e728ad070e02891f925060084173828f09de438c1ff8401098a0f0c1e2835926ce1c0413482fd2142070c1cd8649271e3e6c13f86690529070e277828f00a200848fc840107fe13141e183c526ce0bf41738269214205a438083592506164431f938f0766500419e80248043014414784ef0042207c0e186351636180c308870b05be0bf40b484ab08ee17cc1fe8325098a0f14850925303e6048c8398c8f0ce24c22647c4c1097a264a0e1c051103e008427781c305fa05a425584770801070e028881f00420a3c277870b163618fc32181c30801264ea30845a83871c2c58d84ab08ee0d7c1b0816903860784847481f80a2008440f828f09de1c2c16f82fd062a05ac6e886390c22180c4c985f31f2e44ac1fe80d1288213141e281e303e61c5c647499382d21e2c03c88d3239e0784881849f132634aca1192bb01a13746277828f00a2008440f870b05fa0b7c8fc8344991f127ca118992868b4a0c0b483ff0802130425e84c5078a01e4a2090a1280200940918455037e0a4c1a2866904f62e7c409481f963619bc26f85db0c6a0ffc2608dd1037d0086028828f09de00820dfc4c1097a115a010d36705be1c0417e8315004212949b986390c22182430181bf07fa0eb419284c5078a0cec85081f3191d06fe30186090c2218e40b4832307e606fc40f866908923b5498482d302fa0a4a0dfc1690a264c848db898d037e440c4095373a50647e41ff8401098212f41e183c507360d641ca93b70c92048ca2e402185fa05a418a870105be00841ff8591078618fca1b40218c721844304860307660ec41d7833b06aa207c334924d2612453c88180211025207e9b993ff03c214ac8b2881ea6e726349cb827b10251646941864921c60ffc2008591072e130425e84c50786114c8509424a6cf1c2c58d866f09be18d41ff840109824ebc22b839508b54d367d087c0a117422c41381bca68f0f141fe49979faa3f7c6ee8ea9071a03dc4cb4f1d85960b0c14a41bf9f4e06fc181812f02d12a7613f930891a73a5c9739096903f09fc888405180a218d458d863d103e0b9c5e483f907ee18e414784ef01ce03b454e934705fa4c1c9a6843902c64d2c24f8f1d09ba4dec924834311a53c760b180e705ce2f2478e8221032e1e1c469936728f612aa9a3c4ef051e014431a9482979305f4a3b4a5b89ce1b7240fc0510c7a18e431a828f163613bc385830f05be2c6c12483f901ae039c076816302d641cc9a3934d26e607840f18bc902061e1c193827b0e2e0ab4406848d14b620dc40f94211035296e9c28661289634a49e58a5aa70b34b43568d32a6e7035c21c934b12c2127ca148992a69b0ec41d68447088a0c8419e93d5052d4d1e1fb84dd26f60d0c8c0922ca2ab13141fd4f27899a133c4c44a97899a133c54b4ea785ba2d7a557ce9703c1296e206841315212636006827d02362aba2e5c2e9268d014679384ef051e3a9c52d816302ce03b407892a10c922f242da9155269601441de85df0bb6172c1fd870b269a4ae416f816b20e6264c4c684ab27d64aec6b192778d4e35aa4c6c5df077a449c1ab940a80a3059c0b180ed01e2296c277828f1d4e4a845e49155269619242da8f27091a039c06b898d12c213e43e1879f21024dcc16f870102d6512c4c9942900a202ac06680e31f520b4c3308ed5227a0ed41eb8b0e80a349dc4698123032e01442228298a6e713bc147908e931b059c0b180ed01e2296c277828f1d4e4a845e4915526961924793848d01ae129434b9471211e0b7c0b58993131a)) (q (ReplayFast.packedGroup 6 0x1aa4691949b1a2d2426484867b0ec51f961a8836f0d7a1aec349845f08f233ec3b1d19522a50d4635e86bb1a2615a41a88d470d26117c23c90bb222a1f9494b43519a2615a416782d30cea476c15587630f221aec484805b0cf60d441ba8d3a920714c40e38caf03a6329234ec6bf0d7a0c8c59e453180ae071c2c081e119da14c4651869d194d23fe023820f22d91a760e3869d19521ac465684771a421af435d89028d3b157c0e3836d0d4e32dc34e86b123ee1ab465688ff196a32e423c924d19651a761b680671f2114c667681c70b02078402b86bd0d721aec0be86b10d4e1ab4298855326ba0a44a04869d19ba347c1c391e10f021d746ad84790d2615642bc93751a29356e0a18cee9a3f1afc26284bf1a8e34e419191408d3b14cc2978d4d1a82190c34e4cdd80ae33b435886a70d5a14c435e86b926ba0a44988814319b914c635e86bb0a6235d46c98d951a3e11e48db80590d2636342bc8d5b1eea35a2676d49f19da5284a55c6b10d5a35d2a50c4510292050c6734ceda93e111422386ad028633b2a4fd49f088a071c3568cb4a93f071ca4cc6b1195934863538cb69a0b1a9c0014cfb8292345a481c5790d250d4e1e7832e80af0d4c0e9805712063284353805699eb347431e8d228d3b1afc35c869c9207074c0e386a7195d23fe35f86b90c461894658869d8422240a02bc35303a60b4c16782a9038e1af435d80570d3a514c65b469d8d3a15e447f469d86461afc35e86bb02fa14ac2a98ca119f61a7423a8cf499f71ab46c94cf58d7a1aec2618695090d328609e8d0080af0b4c16782a9038e015c6504cf386f60e1c69c4ca18d7a1aec6508695196d328609e86bd0d761a546824057838e015c651813d19e5015e0e380570ae632dc47fc13d1a09015e0e3805706a6074c16982cf055215fc2ac81d3038e130c0d487630f2223fc22f8485194233ec09e8ca89943071c1a88ca106f6340491c8139088e33a2650c1c7195e32841b68139194e111c64f48ff8d761a5a3f7cd6f06f632b21a9c2d3059e0aa40e384c303c2338c47f85590b1a15ac2b7848b06a632dc6908d051aba1fbc6bb949b1b2d0d4e02b82cf05a60aa469382d5059e093c35d835319e634742338ba3186a17dc6184353a3ba1d8c3c8835319e92e8e5ce867b174547f66a6836f197123fe0be82d3059e0aa40e381e10a92338c35f86bd292a14ac0f091fd09860c8c24582d3059e0aa4a4f949911fe32dc6ae836f1a8d23fe35d88fea93f0b4c16782a90b2e526c261832309161aec6cb88ff921219ec47f549b8d721aec2818706a3fb0b4c16782a909860c8c24591fd1a2a345c690846111fd47f619190bb0986122ca4d8d0519fe47f467d549b8d76242447f867b196e04fc6bb549985a60b3c15488faa17742ec6568d5306de34f285dd0bb194e0de469c50bb86d60e146544ce38d7a1aec85d41c78d7a0b3c35d82d3038e5264a4f94a10552526ca298ce2a95352a469e837f1ac1338e67182d3059e0aa435d84c32947121434b4ce39e2e338c22384450d5a33b409c8d0299f3337c09c8cf499c7338c1b68cf90d5a351409c8ce188923382671ccfb0272338c35684491ab5526ea50949f2932526ca5194ab0d4e35741b68d46a957111c3538d05027233baa51d4a30d62354aa54c383071234eaa53c6a71b2d528602094a129315296a52837306fe34e2a52cd5106da34eaa51c377292552861b39136a93f07540e88d2ca93701bca4c83671c7552660e881d51a5a52640e881c729363442401c39d08ee200aa4ec6a71a69526e3ae86a71a6a1ac46958f17222a349aa4cc1d103aa1e0469686ad1a661ac469584451a4a14cc8fd84490072337aa4bc5751a61525635f86bd02fa0c842aa852aa9231ab4358949129271a9c6bb5491888a1a9c6c952399aaa34fc1b78cae8a6314cc2988d4488430f2429c9239084102460368041038e0242a47c551210d522e20585bb21a9521ea438a1f0b8a282aa43c5bf0b7a28321a9c06508ce0d4aa41c6270b4a07dc2e3525f89ba497c22d41a78abe069a14fc2d1053d51ee2fb8f4ea8ef0b6c2de90d4a1f30ef487c52858a824a12a38c06b23c951ae01f9136a8c3104420989d6a85350a48128ffb06fa40aaa2fc1411b9150a6a14901106d24102a14c34906e250a2a2ec75d222950de0e99436a8af083c3bf5437841e4daa8a9c56922a550a6803836b2049509626e83eea843135c229540b898212f42294c6d824a1162500cc6d140210145054c6d8826103463649fb8822105c4fd4f1585c23c52a00c2e50dad4c5624f84f8a10f135c2519086a5e30b9c0c69314a1df1f0c3a0908125b24a9c724c0ab1c913e3e93485e90d7e3e3a793c27f14fa4bc2631c62d0e4a1f1a38cc2e50e024f82301c4cf0992522c793897d05ca180c256871921de262c37b8c62a1df1ae42da85db130e3d344bb89730dbe43bc4bd53cb886a0f8238ccf27099e25f417286030d72522c26492450e321b7419a84450dee1c0495d897f1316261c4c1849b0cf6161c81f91a3206d1fa62c686488c0750049e584cf102e206c793948b09921fa44bf8411130e180c8d75401a796133c793948b2802176c2f389870822502c4bf541f8c320feaa05d40b0ad646baa05c3bd224e0cd41d6803d230217caa00d3cb099e522c26483bd248a0cd44bf8411130e) (q (ReplayFast.packedGroup 6 0xd240cf80570d7a05f46b183c915fe227419783ad0f0a01043ee819d03ea46cc9848d7c915b14e42ae85890fae431c93d8353198d000e39687ef033e1afc35c80031aca153c2f4862319de358c44fc55d246d000e396811128121cb408887ef033e12fc261845b0aa6328c0be86bd098a1afc02b819f0692154c00184a50946225457f8b010a56102c9f58b028007154c1a480570d7e131435e82cf05a6000c33a88ad113e2b9c67d82aa915b19d435f86bd059e1aec169867b115a2bbc1558cbba29e4552584cb110cf62c22001c5530d7e1ae400185f1042234d435d91a31a59000e35d8d7b2346000a651c6bf0d721aec2ae92370c4617a46c58d2f16170c54384472d8fde067c02b84bf0d76130c65d872d08a63634666803507962bfc44e8b11065a12942548781218e2c24585875d0fae19ec6a98d93194615740d284171331364e35f86bd0d7205f42a4852b0ada162c2f480029aa7067c85d8d93194736046518ceba22a3462666cd8d00ae32ec39684c3097e114c3f78349033e1af435c86bb19d63e4466685b507922bfc588832b075a129425490c716121f5c33d90bb1992360c6c08d530e0e46dc32450bb8aba18ac8fb4ccd80ae1cb46668ceb21764abc3568cc8a1771ab46bd4ccd80ae361c9578ccc9f2314cc29e8d7e99d7012c6c9854900ae33ac9578e8d1a5d364e2a4819f00ae1afc35e86b90d7605f41e48aff113a2c4425284a90a562c242b6858b0cf61c1c6cb4d8d80ae32ec39684c3097e114c3f7819f02fa364c6b185491b1a35947c883cf198e3a346944f918d7e1af435c86bb15fe2274254852b1ada3dd62c587069b27015c65d872d0d5a35a26c6c5490d7e1ae467785e89aa7083c8c34353806a0d4a677c63f1ad933ae02b8ccb22523302672c34922a932ee6728cbb0fde067c02b84bf0986116ca04855319de354c6744cbb80ae0f241e58ceb255e32ea677c6bb15fe2c442528b09234619ec6774d538d7e1ae42ae8d5319760694311862b0bd233aa6a9c0571d1a337a681c2ab15c52bae33a82cf05a60aac5754ce7862a1c320e3c1c7098612fc22941c780ae1cb4a04419f86ce340c0cf8787038e339c1ba836f1a75339e6558369194d071e6818367033e1e1c0e38ca91a720e046a847ef80ae131425f87ee833f015c26284bf033e1fbe1f592af07d1067e0cf8d03038e111c6c98ca91aa20e2c6a9419f8fde0d9c02b82c905a61684673936b033e083c6c682971a06071c2228d271b27364c65583711959364e1ba83791ac136363f7805706ce168467392af098a12fc1f44ce780ae131425f8ce70efe0faa673c4c5097e177c1f647ef9b1a340c0e3805705920b4c91c8caf1aaa1d841bc8ce70fdd33ce6798ca906da329a6c6c1c71a06015c16482d31b2632a41bb836d195a36346534d93838e015c16482d3070e0dec1c78d391aa6363667387609aeb4514655837b1aa10d461a887869a070d9c02b809499b7355469f83691ac5327e64f8cdb1aa60da46b04cdb86fa0dac6a84c9f9a7234ec1b88d3c838f0d9c0e38c9f19b51a860e48d2c86a3015c26284bf2562515c1f641c79a0607240e38d3f064605f425f86bf098a15548a08d811aea35bc1a886a11afd0d4602b872d06a135d668181c9038e34fc6adc05705921d841698ce69a07071c1c788fb0d4e0c8c0be84bf0d7e13142aa914100ae1d8416482d319ce35da47dc6bd0d7634f435388fb1a8d33b62d286250b8d336e0e38ca7064605f425f86bf098a15548a08cb7039232bc6558389195a111434f8cb4993f015c8c941c7838e0dfc1c3836700ae464c65541c780ae07240e38caf06ce464a0e4c17d0a921a720e3c3811ac5071690e9287212d015e0e3817d00ae0a442a981c503924e120e3c1c700ae071469343af805e49ea148c6bf0d7a0c8c1d741c780ae07240e38cdb195e526466d81c71a06329c6768057039232bc2ae86bd0d721ab465a8cb926ba0a44a4d8c9f0c4648da681c05706921afc26286bd0642155467dd14f07f533b602b81c9038e336c6578349228a32aa673c44725053376223890899b7336c02b81c5039234b266dc05719b652542bd949099b71ab402b8cdd228e336c6ba813d1a061a9c6c98ce188f2328a66dc05719c20a448a38143027a339c66d92ff0d4e33ba670c6bd0d724d7266ec6ad1a8a05240a18ce11a79328e35e86bb184b15ec3494c218d7a1aec47d4b3d8d7a1aeca29490399560e2465648fb8af211d434947f98d3e000a298c55f26e90d460a28ce880af0d4429880570d7e1af435d817d0ff223ec191852b0aa635fc48184810d25240e3518d8091f70d4429887f9292a34640e38d55247223ec3b1c6bd0d761a4c22f87628ff3240c29883511a32015c35d851d11f615e42b98d551afa2cf434b87f919923ddc6b147f99afa35546108cd50ff20dd46b14c21808e05f404e8b7e967b11e4484c1491add23ee29883511206360435e86b90d4635fc9ae82910fcb050c674435192060b2416782d3098605f40e985490d3a0d442c6856d0b1e0aac3f288fb0906526c18b8c1091f71aec47d8c25184219ec6cb48fb8d721aec383816f0e111f960be85490d3a349c1bc83751ada526c6b0435182fa152434e81d31206015c0e386bf0d7a52542958d2706a20dbc3f28d3505a60b3c15586bb12122cf42cb88fa967b) (ReplayFast.packedGroup 6 0xebe69792af19810d4ea2e872886a300e402b8d1b1a3a4abc7bb8cbe838f071c68880570006016ca4a85730072067c1a88d2f255e330407c914d0a610d462c0805706a24abc682435180520eba0e3c003292a15cc69040398072071c6528ccd0006015c02786aa838f000ca4a85530a72000c1a884bf0d721aec0e384a9161614120e3c0030a72071ca4a86b90d761c1c8aa857306a514e602b80030ec2515c2e583510efe09a429c84a902e514e600181c706a2013c1d8922f00060d440e383b100ae013c29c82cf0d760b4c2618f590552528a29cc003038e52542aa83210d7a05f4984857e86a7529c6c141c780060d4401c8395073232b43588cae807316d4001949500fe069c01c81c706a2162c1a943af99921a9c66741c7800652540e381c90aea19220e3c003292a1cb4001855506421af40be93090c9100e60d3807f000652541d780390d4214e439683b1038d14e63138d2d0ad634c201cc1a700fe000ca4a83510a72189c39583b10aea00e2395c56b161d14e60d3800300ae0d441d794950aaa0c840be85390aa70724396453980fe1afc26284bf07620a448a08aeb1b010ebe0d3807f000652542c0862b038e0d4e1ab83b0838f067c02b8b02834f356c00140398c56189c6be400380ae0d4c01c8ebf00f6329c1a981c91a5a05f41a980390522154c02b80030392071c03f88970fde067c0d383c91a662bfc34f83b3184234d20d3c17d06a600e414885530d5a351201cc0391a4a225c001819f038e0d4c0e480391a5a18ac1d790c70fae2c2201cc00306a607240e38897033e00e469f8d19005e14e41e48059065e1e24397808706a607240e388970fde03dc07c8cd511fe332201cc003038e225c3f7819f00ae1afc35d862b0a5e00e468992a9034e1f54114875d0e560f346618e8d11fe143c669802b1a86188431e8d4c8e570d4c0e481c700fe1fbc0cf805715fe0ecc24688fa8073067c0e38003112e18ac1d790c70fae4aa41e487ef00ae2c348fb855b19e9000e1a981c906461afc35e817d000635ec01c8d850aea14ac2a986ad1b0d00e60018d2f00060d4c01c8d1b00ae3afc2fa823e8073000c44b872b1a820f2c66581c7005e1fbc0cf8f1319ae23fc69740038e56225c3f78057255e00e400183cb1981000e0be83530a9e072400188ad1a7d1cae3f7872b1a8200e4692472b86a607243f78ca3038e00bc03f83530392225c39583b30fde067c29991350f02431c3ae87d70f0a1efc659862327b91e160e387850a62346a3c2c35302fa0a442a98c210ff2361a395c7ef033e015c57f43538fde000c1a98d570072349a1a9c0031a720d4c44b81c700fe0eb43f7819f00ae15661e48afe86a7071c0018d39005e225c3f7819f00ae05f42a483531aae14e41e4832f0f0a1f7439581f5193a35642ac86231001327631391b28e57000c69c889706a6355c1e481c7005e067c29c832f0f021d742a480570d7e1af40be8e93002214ac2b685711aba476c68a45598d7e1af42b5852b129a18e46af4353800607243f787bf0c7e357a0e3c003038e072469381c700060724654872b03ea34e42a488970fde067c02b86bf098a1aec0be80391d1a355c662853907920d4c3c287dd193a188c31385591ab1327635f86bd236635642b5863b129a14aa0e3c00300ae071c65480410d5702342629138838f1fbc35581c7196200e465241c7993a071a659c3230fde1afc35e817d0a9e00e4a4b852a993b01bc02080571939328e6bd80391a591aae02b8ca30d55329e890823f847e207a64ec39d01251aae64e83230d7e1af40be8caf196615d42958553196a1a7c3558cb7184232b264ec8970c4e33346578ca70ab6329467281a5193933962fa87ef11fe207a666c0571947010493e41a780b2069a58cc2a915c52c3e0a48d7296134aa468848ad8d4e347a453d1412939225e0018d510392358c44b80031aa207246b183230d7e131425f817d0aa6450493b48979ad21a7c3558d6b1842358244ac0f107f91efe35f86b9163115662b582118c42090c1fe40398d7e1ae42a782110be1000e00187ef0d7e1ae401c8d410a9e17a467286351a9900e600180391a7e14bc2ae819f1a7618ac2c487d50692015c262945d19ca344c21c83fc8073000c3f7819f00ae1afc35e86b902fa15243df85590072351c2b6852b115622742dd88a68f7f0d2435f86bd112a14ac396c56b22a900e60be80570006152469d87ef069200e41e68cc31d1a34922acc3491a9a067631c9154807319d435f86bd0d721aec261889d161214ac24184a71eea3532001c7ef0636067c02b86bf0d7a1ae435d817d0e5a00e40018539033a15243df83c915fe2c3c44e889716220cbc29587810ab215ac2b6858b161a189c2db8d8f0cee1c523dfc19d0a92000c29c872d007204440cf8057281247ec3c0913b028632ac02083a72336446467e87bf1ad506763968111097e130c945819c913f49ec85a90ba833b000c29c872d00721fbc0cf80570d7e1af40ce889f1ac60f2444e832f161a1e04313875d1afa453c675489f833a000c3f78057113e0f243158b0c913f157400185390e5a00e43f7831b033e015c35f86bd0d721aec0be8d291d1a22b46638625079e0d4c6b38b0f113a225c58887810b6e14ac38a85730cee35aa0cec72d033e188c44f8623000614e439680390fde)))) (q (q (ReplayFast.packedGroup 6 0x3fda355c32306423ff41b7901a8d07105c40d435192da105c4254023804600c415fc2bf06460c9419383510a62140c27f83691abe131a1a8c35106460c8464f435186460c843c29428857f0c8c1928321064e0afca148501193e131a15fc3210a0613fc1a840318062008c24d87ee81270afc1918321108100c601183670a3a1454191872d00620e041b4837f0d5637ec6fa85990c8a3762018c72d012600c43f7423d870e4d52018c32109f21f0c3a090810d064b4c96c874b254e00c4055853d0b6a0fc41998789047a062406a88e3031a22e498e88368e5b008c1b3851d0a2a0c8c190872d1fea401c1608de706f63ffc2cc86451f891cb6011836706460c8439687f91ff20e341608de4912f13741f547f986460c843968ffb00460d9c28e85150b3219147e1472d80460d9c19083750e5a0b046f7472d80460dcc1ba836706421cb41608dea8e5b008c1ba83670a3a14542cc86450d560c846eb409380460d9c00c80110126008c3fc872c908321046f283711bcd21061be836b1be11cb61b3851d0a2a0c8c19088411bce37c41b6872c90830d9c28e8515064621041b4837f0b3e37d2420c3670a3a145419183211bca0dcc2cf8dea8ff3008c1b3851d0a2a0c8c19088a30ff21f0c15f84f907020dd41c6859f1ff10afe1c282be8ff30c843a090810ff24b6495380ab0b6a0fc444e47f980460d9c28e851506460c843b086831fea0dec396c59f23911ca639492d28e5709ec1738fec8d570d9c1604663a11e4c0a293c52726d10b0600c8011011d05ee3e184f882f305e40bd82c08aa7097474a43d189aa0f4495345318a0613fc6b6909a8a330eac35583a88047146401184a90a61008e01187ee84730b7c0c3c27b1ef1008e01182390aa6198c27c848d030d198e11c8553064243ba11cc2390cc61f0c341c74121024b641e792a68cc7008c98a455380464c543e1874121021d2c95386610b6a238c41b92d325b202ac088931d11724bc444e452781663b2211cc0230e5a1fbc3fc80ab00460c84803872d0fde14641918325112e08e405980b90aa6149c3a588070f4a13e424683a907f618e4422452780461cb43f782390aa64a8435780230642401c39687ef0a32149c27c8ffd0f86129442091b70c72401434f8ffe84730c8c01183211fea401c39687ef0a32149c98a82390f821f0c7cb938920fe420439585f50e9612943318163128a46dc79587b90d06401244bc325224d210684092a70b6a1b0438888bf11da0c5483e47f9a5b21efe3a087c32629154e16e84d5291644242dd84b507a108e62a9811125a61d043a887c3101213e43a5848d0cc208e22a9c321064e154c40387a5251e13e22a9c321064e154c3a5472d8642401c69d87848aab140c80340238a32008c2aa84a90fdd1556011848d09aa15543b087c30e59155601184d50aaa1f0c3df45558046135419183210e82420496c92a7015616d41f887bf0f8212942aa907f128a21049c485f50ff121063a0908106424b6405592a70b6a0fc44a6883b882e20da3fcc7b90c1a25523dfc48d0e5b12943df84f480471cb4190814f0d82145401180110a4e14c442080a30ce631b23f7c841014623aa3c2c50121351cb619087ef0e5a1e123f7c7bf064649d419287d582c60ff23dfc4eb09d20c8c192895f07f618344ac841710751e1626a877f893e13d23b0c2dd0e5f1d04840940725b11aae2cb808c8a331464355893910661cbc206818712651cbe3558939262a1464190872d8f861cae3a0908126764b4a394d0a9254d1aae28c853186420c9c26b853108aa1a8633081111ee514c619083272841146616e814f0022007c2468519126614c441980cd01664b243a087510f86202497492a71272140c1908e63079239da2bfc6bb2135155619083270e824204969874b0222154e330845a8a63123428c89330aa60b7426a8937094624e429884f48aa714644998323064a155449b84a3127213ac2a9455586460c94276855392820fec306893b182e20ca298c7c30e824b2441945198a3214c229cc6bb2575146616e84d506460c8428c84d9127213ac4a091af0be617d430680d7106624ec20b90831c92481a298c4d50642146426c893921de13d228cc325064249241f583af8b6a0d4e05581b286a3353484d4187864a0c8419384dd08a64dec1f586610b6a02ac0c342bf86460c841c583791fe9072601e936c834f169c2d58252810f143c28c85ec80ab015407b838d010d015e29a8588809f0b6c2de84cd0d9100a62d382bf0bd1000e0d380291ac2000ca4a86a90d6235ac2b68d6280731ac46c140298006015c02784c5005200e41d192a5012500e60019495007215e42b99154838f1ac46b8419f8d4e1ac46bb403980721ac4a4980398052000c0cf83a500ae00e46bd92b11a59067e0018029199a015c02784c52272024a014c19f0052071c3508d26838f067c0148d270006155419086bf098a12fc0be88a6833f00a401c80030aaa0c8402b86bf098a12fc0be92b11aae07248a0819e805300e4001949500ae00a4a2b92b11962332c0e38f771b09071e2b58573033f34146bd402986921afc00183210d7a155465d80390006525402b8029033e34bc69692af0ad633047bb8d30833f0d243968cae8053071c652803900ae067c02d835106a614c40438029075d14c601c805701f2) (q (ReplayFast.packedGroup 6 0x201a291c5bf1fc1146604281008a2b0c540f1435184be3a82192cbbd0f850c86248921485831bdc86842bf835a315a0bdc1f71fb1024e17d90bc80631c84364402385aa05ea00fc373071a3792008c01125410066851906e802300643f7816d0126004400c87ef114e0afc3c2401180620044396895080230d44018832500321fbc3c280930a461454008801f09fe033416085f12136008c05c928080470c840118ccb0792330a1a8c031064a00643f787850126004400f84ff019a206c1a882c184d20b021a8c8810a4614542f888550b8a02d4665909a864b00643f787850022007c48a8863019a20bc0598023081212a448742c1a1360b2416a8003043900c600c88eb0fdd008e3c28cc70a61006600c80310046132c48a402386a200660b5832500320b0401885f5193a3d3c63682f711ae05ac011885886a3006416084eb06a213da27ec81506471e9498a40198bea0b0427e8093006220dc308882105ee132c9a6857f064600640088321091a146227ec031081a24540b585f5058213ac20680310126184446782f70dce203c3a0886d0046488c27e918f117120ce13487348aff52042068413126513f6425840d12a10b0604988df00622554191832112620b042bf84fd0e0218e431a897107520eb442780231112184446c918d118a23d417180190022023496e818d1f0a1a0e224829289fb024c46f803112aa13f47ee857f8126237c498803112aa004400f863d04d2213c46280cf081a147605a8e768583024c46f89410062255420282c101260c8c1908cc50c72401c812836f1c0d13f6206884e86a3024c2fa87c120fe13f2193c2df1d410c963088092806300c4049832506420c9ca3186350c6e3f72193c093114e00c404988df0bea0c94190883309d60c9c2678f4f09ee0ad43e1874102ae02ac44b43278126237c41984eb006217d41928321110213347a784f7056a1f0c84086c90b6a4dea018c32506424dec04988a70b6a177c018832702d6147449584cd06a21b2228ec093114e16d42ef8031064e05ac46f87ff20fe24c404985f509d613f637382f70c2223321a8c2db11650c9e04988df0bea2224440885509d6133416d86110d9221643ff82f71f4100c604986330bbe229c27780310126237c4b888c309d60c8c1908327127e0ea4246921510950c9e209884a8127147427e809309c615fa049c8950fde024c1a884fd112a1fbc049851d0d760c9a27ec8950fde20ec0494327993e1a0a069c0d30d5a1a8c83640d3a0ea1a9c835409381a60c9c28e80930afe13f426f87108a6313fc84d43278a62147406986fd0dee0c9c29185150bd61fbc049848d0bea325c455887b114625b446185bf12a1034e47780d290f72bac43d48ef8126147435d895e81a714c4193851d0126123429185150bd6325c45580d30fde135c2bf48ab864a0c84a124531996e1472193c51d196e024c29881730a3a17d4049887b199a1fbc35d848d12be008c57585b5115609941708011064e23bc0c690f922bd33363f786bb091a0c9c0b98ccd11022bac2dd90f910d9333637b87ef091a2bac2da9401088245ca631c6f7211921ee28e887b004625b435d895f0125225628e809309fe15fa28ec5230a3a22543104aeb98c613e20bdc003043d034e0bd80d29403471c8dd495f864a0c84193805d1daa2baa4a6c2b5221123b62dd862c908b33cc91c443785b210da419c8ed12e11f2600182d50592096c10f409386461e143f780930642127c3e483ab1066410448783151fa91f263c287ef0646127c28e8523112a188435d801900220c84047808d0752073c0eb87c902e6327c4af88450e2241023e4c32506460ff40b1851d0a46225431087850fde024c0b5894d0dd61bdc3e4868306a3008c1a847c9a07e406c7db87c91e6922561918325112925361918325064e0bfc97083fd062e058c162848505524dba420c25b108121163c287ef107720ec422493b82863b3a41dc40b107521164a6840d108920ce4198845082624ea419c417082220ca341c68310f527ee500840b13f533161918321198a47241b68cc986f6379a662c32306423fd411e901c997f13cc65dc7a30f8d32de35d93c0996b0a3c9f14cb3a7ee1f0a46fc60d25da4b7c14788de994f176c7a04ca38b2e023a64fc4e52135327626784cb10d9229e27188a698db1ae4192832709be131a610c2f102c12c3e16f8faa96130bac14b4aeb89be116a4afc6b909ce426a4acd2dd1f09034e43688810a4614540088321003e034c2f8885520de171440390191d0a1e941e584f8928b09ec49cc2f9055105ee01189510a4614540088321003e034c2f888c301724c0c7318e850e820f240bd4937a606430c27c486785ee4d3215fc2bf0952219a47fc40d09ed23ee87f84f08f0b135c3c248a7864a0c848d647858f0a229c95086390a091e163c291d291db008c4444785a5420c8c19283fd0a4614743c280f10c4123ae26d86b92135238e33d8ec0917f136c37a85048f0b1aec3c248ad84b642da453c32306420ea4049816f121d219e49f802310cd228e451894d0b8a22fa451c5bb0b7a22e244ecfd11ebe07dc726484185f6450a3fcc4db0a09024e00883670032023c04946aba6e2201a049c0930d551e2601d92848e5b008c43646ab86460c843558de91be60da46fe46ab86460c8435583750702) (ReplayFast.packedGroup 6 0x1a6a0e2c50323d506ee2818ce680f706ec169909708ea0b3c2be9397055a3a5c0e286b90d7608442be909700f60b4c1679397038a11d41568e970b0208fc0bf8291038e153400184bf0986078c90d845a838f1ae435d81c6847f0b4c84b8475059e15f49cb82ad1d2e07140bf82910d721aec2a581bb038f071c108c25f04c21c220e3c649293506ee169909708ea0b3c2be9397055a3a5c308949a833f107415681ba820f041c8874027804e018c0e38211033e1e2c67f813d195a08fc69542118d7a1aec261880d033d071e3588062804f018c01388b3038e018c3588d2a838f018c2c08003004e077c0d286830422190c0e384c5097e52ac35884511ac234f41f485588d07018c2c08003004e015e0ef82c905a61d8a013c063034a000c26284bf0d72130c03f86830e72190c04a82671102200c06b80692436390c87a83ed004e32f406a8d0d079a4a7c6378b631f462a42013c1a50d061ce44018063110201a490d8e431126157c311853500ae1f5c3aa84bf098a190c1f68895004e062a44ac4bf0986228c22a48938d62345a401c1a50d06200c39c4881a952010c91488038c7a207a39cc00300c6160476c468380c6084416782d30d060aa40cf86bb09862cf4a514683800616040ed84bf098651c44408454842308440d2419d833a1a0c59c85bb167d1a0e2e285bd17ed06765fc8b410b7e302a031c063033a069432282118d721aec585419d80c6069435f86bd04221a0c0ce949b1006329439c8d28900700449ff8bf48e732b5c1c083751a4a47c4693419d8d721af40d28683155a12fc261942b0022000c35f86bd03391a0e00880030d7e1af416482d328da0676341869d0a5615c40ce81d90b4106762c6819c8d07147c4cb45ef8006342466081f71a5d08460088063034a1afc35e84bf0986200c2f7821102fe15c40e7852b28e2151c22a4211834a200c2f782d50592000c108821d0d7e131435e84bf0d720b4c26186830c7239042d0851728da1ce2341c1a5100617bc34182d3059e0aac3c59154908b18e41fd4683898a1ae435d86830e0e18e40b183fe8d07338c03586b90d76130c89b800d001e04d40b78483012a224c38445ef8422000c26282c9097e1ae435d82d30986140ca4d86830e1618fc14a83ed2476116c01f816b0bdd200e0d28211098a0b3c25f82d30986200c8e1949b0d0618fc1f6923b08b621141548ce3091601bc90d484580da073c8f24803900601a4047803f00865022401c2cf02d11f9631f85ea8e73004455684530a8e48ec295858d0bd60fb2108c2cf007a46c404740639a5a000c6858063195e00b439c8d1900b2084445387e51b0247743af87551f0235fc6b1838b070235bc2228d3e8fcb1e2c650421180c61ce400181df059e0b4c44a8d8104221e2c58c4211834a018c39c800303be22546c086bf098a1aec8aa863d0ae6084239cccaf194232bc39c909708ee242239cccaf0e7233743f247398006342c69f88450e3b150438e406380c61ce40018d0b1a3244dc006803f008633a469f8e9f0ea61d7489d88b92862230c6c091dd00ce017c0a38d5519aa200c6b748c388be1e2c23c8d551ade0dac8a948b99a320b3c16982ab222a1e2c6aa40638006342c16482cf05a6340445c82950526114401f8d3f2582150401d82a91a32018c0c587530eba477488a8d81167a355245cc1a50e720b3c16982a9062a2f3a11fc1cb24ba08fa459c903071a0e3c6b048aba94a336a453cd751ac632bc1ba8d54847f08fc75f48a3897e130c92b48938b261a720cec19d0b412206021919a90f715b4349469580de47ba0d2c1a5007300e46718d970d461aa46ca86831af100e600186bd05921ae435d82d31b0600e435694a71af2365443d8694834b228c4408d5f0afa069465c813d0292341c9cb8d7891030044451817f0d7e1af44408d830ae214ac44981cd1a6d22060d28cb91102228c15394a69147000c68781a5197200b416786bb05a6348c15582a90f16357c88a875f0eaa3e040a48d951af211e40c591a30a6a360a449c1a505920b4c2a3946d23fa2b5a440c13d1a0d06960d28d368d07000c35e82c90d720b4c3418aac90f7143c341917e90db00f489b476385262b5a2cec50f0d25069643d859d1b06529c0088d6d0d7e1af43b18d2302fe259c92e857b0a5633444368d910a9a156c31481a51a991d8e3b186b11af11d8e0018d0f0a6a3c5c6af92b71b2215cc3b1459d802221ec35f86bd097e130c0eb859d112622544408d970ada14ac2a2942a9103348c4408d5f112a365c2b68762912b0b3c16988898cea340a2cec9670b3a21b2440c2cf05a638fc78b82ad15c521ee6b684c5059e12fc169887b03ae22046a6837d06d235e46af8e3f1e2e3d6c1568d8b07d20f2457248819ada21ec0eb8043110235e41b88e251abd22062a3800305920b3c1698447244a446414982ad15a521ee6c183730712357c6bc8f17294d21b66c58d6d0006343c16a84c5059212fc1f68cd1044a0f340fb8b6290c710a4251845290b318345e3485585a20b1c149484f909e215473683c91cbd21561e683cf1ff9213e81c8e7b0796402a425c41709f120ee267881a906f0be47aa482f89d63f02410c41710370bdca3d47ef85fe1bc23c2cead1f663fc2396c2fb04b642ba390c4eb11fd15fe1358ea08a63481427943238646))) (q (ReplayFast.packedGroup 6 0x22bc46b82e305921ae42928517030605f418b829505261f94330811102422c2c2f788c11ee6214a46bc2e305921ae411b88a9030605f414a82930cc204440908f7310a10b8e55e90a105c60b7c45742e3a1420c4c17188d71616396c0be81f71edd2c2e007801d0195235e8508b0b05be235c9ff888e91af235c29285170bd6003c00b8ca3046d2c2e1898fee9603179c1778bc895af0bf455ec2e521412aee2928517030205f430785e904492a462f48bc894fb21f42de885291671d0484088b2927305fc0c1893890d3214c05a886893ff003c00e80cb211a183a4d7c17f02fa077c42849978d720bc48504971911602c442845b38b921bbc16182cd219212f42d948a7831e076244ac1ad220503a605a80b3149d02eea4389af136a16ec4db407392e20bec0f482df2142424403980bb01d11a0e2668ab28afb15f46e181431d9915f609c813d1b6502ee17d82df017601cc10c829903d241cc2a580f107cb094c2be824c81d341ec0cc8047114d01ce4b8909305f642440f482df213a08740cb8073112a03a47ce41c181fe481427b41af814627fa039c2df03d2087417d89711d2a153c83990a1101a0f6c039872c817707a44b882df05f602ec9d982d681770bec0f480bb20f60b7c4b88288817701144b882fb202e07a434182df0b4e41cc05d83e50a9a467c4cb40bb92e2424c17d815903d229f428785e5233e09340e08a7d0a862a4417d930703d217948cf824d035e011404783a912e2424c80b80bb25ed2a460f482fb14fa17948cf824d0a86143c4b8909302b207049839113014201720e0c96d038129f617d897121220b7c8508045114d25c616f82d300060a4c17d82d514fa087407183170d721aec08d897102de1c1a53ec16f05be0b4c0018293052a1afc16a84c50d7a12fc17d8a7d02b207140688253049a071c2bb940c94fb0b7c35c86bb05f60c5c38382df05a6000c149812305be0b4c001829302360bec16f831705aa2a4455686350bde29f2556c253170203aa548c2df05a6000ca284a7d80061afc35e81c70ab218e40ed888a932f071c126497180060b54011821d0c6a1a0a4b6c013001203324b3c3550be5257e26b8335219e12a4260845483e307c47b8495582d630624a8c66f27262c6a4a0c5030f7924fe90280fe812f025c37649338d161a1403d493189264ba2495d431001a44da48ac4e327861ae487c842b077a0ffc2f98915117210ec36e420185e2139c08f8200922b0ef41ff85f311724dea487c1e9017a03a489649098dfa0bfc37649038b6a50fa47fc5b5163523d622b929908a523be37a88eb85d61b6246fc35507f906a626d86ed012e1bba02cc6190c2601ea016c02d00b22af40d442178416085c16b48d98ada196c03d48d7801e005c04648cf834620f2466d12b231523161b984192292445a461c09d008a004245ec66f09f62c6a04bc5732192169c04b48b98b4e15d403d40fb81f641e40ab47ff8e921ffc4594339867203141f548b3a5b24a9c05585b5260122ae1e1861307fd01c634c923f0d2500460088070914f004479348a380224d821a2c0110689225600893d4912700449d6488980224eea440c01116fd08c6008823084670044119480d802229f2401c01111791fee0088b9e8fef0044984478b802245aa3b1c01128351ce6008938681d7004407546b180224e8234dc01126891a0e0088f528c0b0044977457d80224a522bbc011257d157e0088f9a8ab3004430245358022494a295c011248512c6008927887d3004492042918022437211fc01122b1071e008914e8377004489141a5802212c204bc011012d01ee008852a804b004401240638abe01640d48535005a1fec3af4057808601bc1cc836525760d1a013c027034a071c16986bb059e009c03d81bb047e015c03185810006076c04a8d74847f1e2c15492b88377015c031807b004e16040d28003038e076c04a8ca5071a49da0cfc4cd09d64b8c27a82b528cd015e03d802700c616040d2800305920b3c25f80570376077c0ed816900d651ac0cf41bb804e069411f807b059e0b4c44486bb00f62c1c2758027091a1ae458284cd09ea1f0483f805705aa0b3c9c886e119322b2a02bc06300f616040d280030376077c02b831515e1015e35d806300f6160400181bb03be2c1c35c8b05004e12340d282d50592015c10e8abb0bde0b6c2da8031047f140c5804031899a13ac018405780ae018c03d8581000606ec0ef86bb160e1ae45828027091a06942818159038a2c045178657099a084627587f6838b011476e405780c6160403d800300ae06ee031807b0b02000c16482d300d206ec0ed91e50ec506ee0348027034a0b2425f921b033f07148f7816080f7067c0b181bb00c61604001823f03c608440cf93bd0aee009c0d2807b2425067e0dd80630b02000c11f81e304220694013807b098a0b3c169819f00e60ff211fc06d0376018c013823f243633e211fcce1293906ee0d28063004e1ae403d84c50d7606ec31e83fa84230694031802700f608446ba8011034a018c01381c70b02000c10881e302fe1afc35e82c905a62b8c0dc852b28a22b5a108c1a500c6009c0e3821100da47bc00882d50592000c10e806d02fe1afc35e84bf0986486c04a808f036206b4021852b08b6152c2f78b46842301b403d8581238222aa0e3c503062a) (q (ReplayFast.packedGroup 6 0x5c12f825b02e202342cd89af103a22a4445931b1149007602b8311061a0c5400e80392141015e47b801d80ae0c4459e801c80af015c42b8172803b149428f82f30c42015c00e8abd062224e455d816323f1015e179801d0a3e145c181884700ae0c54132859b17ea018c6364057803a0c0c42385250a3e0bcc17688710c42215c55e817f03061c346918d9100ae058c154405780ae08ac46448718d760c148504857803a2af4429c16f02da217c4938bbd11b5211e17690a0907b4f7c96c42f3803a09a4133889080af3364850401d801e007440b805705e620ac45888c9123646340b6891110be032c26c877125a10bce007801d062a0c34188816b02de42840658871107a0bcc45d4057902e22bc02b885702d6232240bcabd001e0074423892711820c54186831102d64284065887d05e702c46684057915e015c415815d82d6205a02bc8af001e007402b815d061a0c440b588992142032c442885319a213ac4b88cc704d621da0aec057115e133413888b110be0b6c8c6891109ca0574179816727c648b41de892d0b6a00c424e912712150bce916863723f105760ac815d167a24b41de82f705e647e42fa8f4f0826242c31b934e85e7059c0b190a11a0e04e46784057915e0c5413888b110be18f4321918d1222015c0ae83bd05e647e202bc4ef00ad22be277800f003a053c0658057097e13bc411c00f003a053c0658173061a0c445cf90a1115e334225fc82b06222e7c41142f382ce42849a7802680af0c5413886430c7a2af428f85171056249c45888c9231a24448fc922d07e246bc0b384bf09ca015c850888d05e532e630691f880c7003c00b83151b0602340318cb8998f105ca3b4cc585ce48fa55ec15f157a0c344154cc38606209255ec15f0d722af44154cc1860e21a265ed2c924462dc25a6c25b1699148629085ec996f143c1a34cad885643e2652cf9702c6121252dc25d213d1d5e1788a5a801b0034004813483130f3429d81890eae520a651c88125ed05ee0bd8e4e994313b49db4247860a091a64fcb3d1fb5085e00182168673139419c48bd89be22f2297c52f19d908f61bf823c853f0b2c14f4c9d89ae4b3a2f7c4d70bdd16ce37985b291b3060c46c4c9b89463732368c2e10da1326617c910290c7135c4314107808a041a53fc4e327851ac616686b092ab255453f40238592008a64bc5d3267931be0018d0898db000c6874605a60a181261bc303217104769ac811c868b1fdc1a24231860a08c20fcc54303f108be177822e8ec70c143b146b185aa1ac2610c9330dd92c6617282ff012d27fe2098417160525262148917894a1fc204bc6f7012e0b02473c4cd099e28e40b58afa919b105c98a41a98dea06a2463c49f006122660c081830d760bfc16b48698d7230da294c0b303650c2618482d682bf1ae40af82ef21422b5c466815f05de149428f818102fa0c1c0b2816711ce21a43108c210a5208942da892d1192248c3c2c4eb1e9914a6183830302ca059c43488cd0a4a147c31085290e1e245c965817f0f0a231a434c8e702be0bbc0078181002e05f42ee82251792099c48b863d129221a40ac808d113210342be4949a3f2183a48bcf4113fd239e294891a919b057c1778b3c911f13041f9848290d30bbc0c0817d0bce0324112415f90d2003c00e80cb019e485c0af488d8042028a0afc00f003a21a40658997060e003c00e8869019e0ef4065899702be057435c85250a3e2cf40b386210b46131a434c5290d7221a456b88cd159e223c292851f0302060c59e82d7060e059c13886210a462232466c8cd0a52472c2948ad716312336567886995ae21a2447c2f102e521a64478869119a14940bf817d11ce265c183827103be4ab43228f4091cf14a40b9488f8a5205cc466826d060e265a434c8cd0a5201fc44788690146239a434c5290996103443481010e7e1f1c48b8997061a0c2ca3e892c90d321a405a8997061a22c2447c8cd111e21a44cb830d1221251e21487f0911f14a44a3888f119a01fc636894902021cfc3e3931498db09ac488491795ae05ca447c017241a223c0c1817d2441233629182e3112122d61aa88cc911b05fc3c2888c8a5305b463689ff0a5222d442f89171246136c73b84150bde242a62bc67b1d0d245e05880b31162423448848b598da27fc35c818103060b9462b830d05ad14a60b788b5058631b44ff8c6f12223d2c43484db0a3e14a49f185ef259e24b4349890b122e19ec2048e74916b217c63689ff18de24447a588b126061d343d184d310d2136c35c90c90db216d42f7850512163b54204943e90d322d44344c6f89b6176c97283f1088a1b52636c7030d7231b485082eb11b531b618188f6915f02c44574c57830205f4172821d05c52b5e35c8ad6984347e44a4c40d082e25225fac17f05c20c541868d2321412f1e1818c9a916b02c405988b4977b0b9c5cfc18302fa2e0614a86a105252dfe37c92de96c7127c26684f4968f009c95d4b3d8d760c2c8504b19932e05ca291d3ff046e0b8c58c890b0b2e0e9c1cf88f705c6248c45885250a2e05fc0c183030552058c09985f3122e17b448884990a452c669ff800f002e4822585c4e71841235e09c8ed68fcb0b6c2de841121a90b8e17e82e28bdf12a428242e385c61f94013816b0d721314007801d019617bc893945a8fcb) (ReplayFast.packedGroup 6 0x233440c48f787221b4e369887291d312b493f48b9824e12c23fac3f70fea0c42369c3910da50e5e45c839507320e5c70448b9917237cc1d08df491730e8c1d29026915f05ac494483f81561ece65f83d28f2b19d472a46d382d6247225cc8e90722028c41f44978f660af4369439182de20b426b88af125e12e4486839108121054489885912490e4625c816f121a1e5448c8497105a0214457892f0d760c641c88913077a43e445c842d086a208c879803d1bcd232e37a90d2915f232c0b788ae9197053425c831f063623f448084ed0cf605bc48688f71226125426a8469125242fc4088907124a3f0423e88ca920f1bfc3de88dc92031e540b7891891fb0534269816f11ef1e5425c890d123212543d9c6b7063e0c6c18e84ed0cf61eca46dc319063a02cc26983d28f2b128c3ca48c186c2023a45cc4b9121a2304416479582de236c4898795097212844864795897224343ca840910591e5641684b9121a021445c43918972243418c831d02da218426980b307221e541e948db89722d1a293c319063a149a467d4030b31232637f87bc918719bc2fe48c1810a128445cc319063622e223ec3bd09b24bdc07891f90be618742c8847d1177009c26348b99bfa406c9388ffc91630d1c43148a9810a37f21c8c319063602141c847a18aa21b523cac7950f410f4618c831d07a11e8e19e924e8f3b43c445d92448e8b0c6418d8355078a3e0c7fb833d03751b4e18f831b09da19ec3da8f2286a70cd43a286612716502c2da8353224d0cfe1aa848526f2501421784310c724c6425f833f062112e60b7882d097205bc0b68861095222fc49484d505ba135c28286f9124a1e7448986d3066a1d443a288090cc21b242da938a897305bc25c46d385ba135496c81550156044445444b9925e1b4c49484b90e1217ba3cec319063a103c1e844b98f3a2464276816d10c21ad418f831d029a12e23cec4a706aa1e747c1816307fa513c1e283a90762010c0dd479d8a0a12ec65246d3916224bc45c85ef115e249435c879d0e921d3483f87a3118212b42698fc11226232c1de80f1269e1b4c34d48c1829a1adc18c831f063a1de427689192576244c20780b307a51e76254879d12260ef419a934f224e22ee36686d30bce11640e2869a8f3b053435b879d24ca13b408888dd123219bc84348b98dfe17ba458c7030bdd22be0b688608f3b0c6418f831d09a602cc3bc879d07a6103c49248a992be244a452cb0f120d22661de88918b6a4d3a3ffc35510dd12e626a84b90ef21d443ff93691225222e2dd92a687a316ec1e8488985be4542442c2670322164c0f1488181d605a243ec5cb02420ba456082090525217e04f852b10ad214e2e5830310be21f42e5812110a609ec1748b7c90fb030c42b48778146286a438c56f0801217e42985cb04f60ba456080e3017a14aa429c5cb024209ec17487ad0526000c38b809f10a614aca464857a91a12c2429c27b0f5a202c0124363a54e1b24268898083e30ef41788a7f0402137c35c84c7195a148c0f8842d00f603ac62f93d106c60092428d2bb077a03c497b84c7195a317c21685230e1a204c9e8484784f62c22390c4d10e4120ae8b8924d208d209625784ad0cf611a2411c31107fe44ac96186190b21207616e90d48e8b13747b9874b0222201c3a29260902f01d484a480d89be1d8a401c2590e61093e17c825f22f246a40d682d10cea1cec12747fb89961c82007c2ff05ca138c00741af835e2faa3fbc1471b5d1f860f482568f17105c907409783a21f82007c00f012d1d8e0078b188e73003c610470d801e328a34ec00f11851a6e00789148c1f003c45c4059801e0162302c00f126506a600781a88023003c008455f801e1a721a2c00f06891566007932c8a6b003c444452b801e2202118c00f046108ce00782328a4b003c61b4523801e203228fc00f1005145e00787fa897f003c3fb44b1801e1e2a1f4c00f0ec50c46007873881d7003c07542f3801e1a6a171c00f0c090a46007855e846f003c2ac41bb801e14d20d2c00f0a55060e00784b08303003c1f4417f801e0a420bec00f0375057600781a480f7003c03d4025801e0092031c5b5279900e609d81451b7d003e0ae800f0072148c0bf8181030605f403182e11792226411b830f10d2076c31f8706846f018c00780390a46057e170873480c7018c0ae817280c7003c0be81810072148c176821d1792057c03182e30c7e08da171c00f0072148c0be818105da0874064815d1a6e211c1818fdd1202209420688fc82bf057c661899682bb05b4007817d030200e4291815d05de0874580860e82bb003c01c88530a45018e00785250a2e0bb40648a9080af0a3c96f4039912205f400782e305c2060410f85b515ae22a401c80ab036605ac4284039801e06040be921105c500763228c38802f46ec5009049070e381a007c01d001e18440bf8181060e3622007cabd001e249c007801d04b6205a007c00f09de007401c801712460c5412d816b104621da01cc82b097e057200bc01d060e2af4007801709de149428b803911220c54188825b02d642842f5882314fa362a01cc01d04b2097c458892d09d6331a00bc00f09de007455e8b3d06224baa007c8cf002e007412c800f1121005e55e800f02da217c458892310564c6c493400f803a2af428f8517001e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x180c27b87c30e824b64055881d0b6a1dc4170849b142e3df497085730d76195c11181ed13a60ef40cc84dd0ab1210e3b882e10936285c41fc2692875126e24d89f09073127c9a6449b8ee2260c16e849b140e522c509883385c220ca24dc4ef106a284c24d89c302e61dc4301898305c2096c5b687c30efd126e4c1882f101e41fc84083bd254e16d424d483593e21dc413489d3064e278a3b8c9b10ee228543de89d28ee3260c3318a070ee2284c2de9477036610440558e8913f91dc63b892df142d206616f827b28fd1dc64c189f10cc6281c18dc31b09731f0c4f1874121024b4c3a586610639126e3a492d901564412235d2d921ae4a9a1e8d12713f90c7e65992fc8637135427584f5091a126c1a989fc842316d458d8a1509a609ec16f831b0b76171450989b104d20c9ca1d8705142e3de4508849f04210c6e18f831a86c705bc508431b8d8209ec16f8663254e26c4403874f25a6044414980030e2e080c193816f06361c1a18fc27b05be0c7c508849f1ef21f0c27c840b286a284a18fc6bb05ba0f1c13d82f9029e447448485730d0e0c7c3a8880906c50c7e16f930325a626c40888ab111450c760888b0f13a50c6e16e8a11286a231c50b431986324d2215cc42d102503fe07f82b9029e20fa18cc3f925850af6182868f0ffd0ae645784b901fe133c18f831d05720c6435a814d1d3a221c15e886b109a11ac4a992bb004e12941a942bd85720c6425c80ff099e0c7c18e86b5029a3a7427482dd07a250d418d894312ae137415e84f90f861d048408739a5b2149e36480ab0ee10c6ea1a8527097203fc26783d10d760b7495d831b129613e498d88190f8622dc3a0908125b24b4c3a586c90156044433085b525e2226a293c4b901fe133c18f831d0d6a053474e83d10d7613a44328838857b12e4274841105790f4625c80ff08d650d4421840b07a111ae07f84b9099e103429342b9901a0ae218dc4b9286a20d420b894a857322bc44386b9097203fc15c92bb109a254c20684f91976236a15cc88701fe12e4267814d063e0c7443584f51d3a1f0c15c88f30e820554337811111490c6625c849f110e25bc35d84b901fe0c64274895b109250d44b5841709f21f0c3cf88db2576253a18cc0ff0972133c18f831b09ea1f043d78319024e11ac4ad813312090c6607f84b9099e13d43e18741063e0c740a68e9d057205543e3879706320c6c42492c926b6253c49e8335027233da377c2c30dde499c39c45ad8852137c35c86d5219219ac16187390b5a1bba457c49f0971221e25c84eb01fe133c18f831d0d6e053424f8e9c90d712e427484eb12b9212e3098738906307bc295474592c614aa378c3050d0e1bc2300c42f273116ce30085b28da74d24214874525850e461a0834300b224048fc40ff872203fc36943eb82c6100219cc4e1077a182c19a842d07d60ce405f831106b244aa34ec1bb02d103162148967077a182c34e9126817f02fc06280248f2b15142a187568dd30c2c25842bd882e0af441c449786ae060a07fc49f01fd0d761ae8f82857b0c6418d840b082e20d441892bb066a0d5469c40ff892e03fc37484b90f2a05ac15e482d89c210a443547b3885221ca15ec6b7099a1ecc275831f063a3a7415e92e30cea133441684f50f8e1e5c214831906364d6c439890c8f67239436f84eb1096250c2e5816b01561eca425c4cd0d820c6418d883909ea1f1c3cb935b126a0e4419a816b0e16241a3cac497110e256c25c86e901fe1e544a1884b12ae1c6448c484b85e21e544a18a7f0402139c35c84eb10961f0483f8fc110a22342425c84b10711e5627588af0f2a048447248af881a20e2443c0ff02d624a407f886f11b921fe348817c90f34aec1de86bd004e4d3c0c184a5066a480a412cf5109151ba607f849707222094374896512d2139c3b1891c90e712948c544fb9616139c27d875690df048445e8b0a90bb10a418581bb269205a43a2c3f909151ba624b80ff104a22bc07f816b10ba03fc497882d09ce1ae418c831b0dd2249420b84f90f8e1e5c9ad874490d7129422b4865a57620d242ec49701fe20944ae895b10ba2462430c6f31909217607f885b89ce1d8a412c82502d62462412c82502d624ba412c82509711d16214890d098e12943a2482582d6209418586c10722237465a8710904b1aec18d8f7d104a4b0c270916e8e4f0c2c347872690334aec47047ff8dda1bc4306871089730e4425c47d3886204b408b926a81ff125c437839110e603fc26584cd10d61f4c43f40ff90320e4443980ff09d61adc24b8319063e0c6c18e8e9d09ea0af43e3934d0f2e17d49ad88650ffe46bc6a7840d10d503fe44380ff107f0e440b940ff81fe50d443c40ff9032125c1c8887306320c6c20b84f90f8e1cfc3cb935b10ca20fc96180d70ffe03fc8128315027a3c9241fc49710de04cc42e4825a5c211e4240902a8f2b132c18c831d107e2c2a24bc8f711fa049c47c885d10c2125c43f84cd09d20c7c18d84f50f82216c3d78795106d125e26f84970ec6221a24bc31b092e209485f87c5119921661de88590672240648090f8920f0c6418f831d1a96352474e47b3905a0c6418e84cb081a1eca47ec8f711fa23e60b588f910a62372480c42d062123f6430831b063e13a423590bf0f8a13d4466c4cb099a21ac43f871910f2) (ReplayFast.packedGroup 6 0x4c1483993b9046e094c5568117202e09f426193ec8fa314ac7f48779878a4e023a3c0ab06520f4a38dc0c91d11194603181728c4b405c84981348b8f0bcc9a4406380c60844213c0a317f9018e41a8063084e05ac9ca903104220bf430f80f11ec2318486992f7062a0944129831300c21f44168829714d62ffc98d8c1716d5109e03188350422109c0b582fd0e0e171c17081e904b603c497b829f1a6e0b5a2e3c84916ee291c20b93150f862cec11c8b4a884f018c41a816b042213349bb940f084e127c2e387410f8613e427a840d09d631fa2e3d31d26d22daa213caab1536291c275849f081a1b6a0a5c4eb0dc9018e41a806302d60844a1a814b14d6171c5ff8c17262a109c5f9458b810a161c1c9414ba86a08440a582110b8e162c24f84f90f861d0484092d925a61d2c95380ab022219842da8b0f25e22b9a2e3c417081a104c63d83af18e5162e24f858b09f21f0c3a09081263a4b4c3a581110cc22c3c5a5458b882e10342098b7718f631cc44c92d089370cd425581be82970bf4553849f082e4c543e187c521021c8c0278a47029619d424d858b0cc228cc16f818d04ca4e7c91f8071280650622c5c6b30c4a44f224dc2df15d616d4519818d04ca4b74435414ba69217d457585bb09362a6a038d07300e1018e41a821100c61c1c0b584cd1092221c0a58bc31556324c20b9315115e1f043e1907f0e82420496c92d30e964a9c05581110cc216d4978889a82971334275814b082e103424f8aa718f613d4213c46b0f85052e27584cd1092221c17088af09ee1f0c0a5881b173a2b34132832682972a9c0c38c3080c705ac26680631556127c0a584f9081a104c63f8c75075f137419a90f1075e49120a5cc0305ba1f0c3a09081263a4b643648b7b015616d49fe8b1680c713ac213840d0826171c0318a6b17e6177c41e87410f862d8a031c4cd0296018c5da8bb3077a177c9a7406385ba09a426682f70ca231ac24f939100c6309c33a858b0b2e20dc9de8c988ca3127c2ef82f705ba13ac26684f5269a018c3e185f50e82195c96c818d01560fc48f891ae829713ac52c849f272213d433a87c50e8e052a2e3c4eb0ca2171c3728b6a8b8f13ac2e386e5893e48522e3c2dd093e171c5b24651948e2a6c549849f05b6171e1de88910061109e27584cd09ee1f0c3a09081084e29ac9b492d9254e02ac4508bf2884f133427584f70f8642043a088bd084e2964969874b022219845878b9c884f07d426684eb09ee1f143a387c321021d043e0907f0c461ad417b8f4f0dca17e433a814b029a4da496c92d30e964a9c05681130a6e19442e387db0e36109c3bc414b84d20b7c24f8a7b04f620dc1938127004201fc0a581110526063451948bd89d622f452c920f165522f626684eb09ee1f0c8408741117a483c9b492d9254e435c5b548bd899a13ac27b87c120fe0bdc37287c32102291c351938c916f105c2068c7a915f1334452cc0317fe206c5c74887910e105c5bb4849909213ac555931b1925226e4178b16910f2dec595881b16ed213612d8072906b084441a94351922105c98a87c30e82127c0b58aa9244630045bc82df109a0c5458a8c33031a09ec435cf85052611247ea484d9efa17d457585b5162a06341328f14906b084464a884d192221ac5e0816b192a13ac41a825b00e63002435c41705ee51ec2678886909b0844426886b110f05ac554486b992a300413184eb093e48540398b78909b32546008211178205ac55484cf05ee13ac17e82df093e4e449a6921509ea30cc33a85f516f21f1c41b82690e7e058c18b91f9004231f403f80b3081a0402424ccc7154e483c9e392d10cc6485420986610b6a31ec246938b18e520d65548c910f162de23bfcb6d0f8506a617781a8842308444f84771862244aa350c66f05d61b2c208c3110d350f46173818d04f62e021b1c6a105290846108836302de2844275880d142d0d8e0b7836302d6260a1b1ca15042228442758a17286a284c1b189b10cc61eac2de8a07100e06cc1de87a501564c5420883d086c70b741088a1109d6285ca1a8a13093e0d8c1088a1109d6285c4e9849b2692325c4f182f30ce20b8491f82f303324e7a24dc6bb195a137402c85e5068249121b1ca072212102c3554211842227c218fc30721b508461088362863b042c3bf4063899a00c4031934c842327c40b5821109360c7437b89f0863b285c3b88a130422260c18e8a07063e4bf44d887c120fe3f044e181e9060e4bdc078886913e20a7e085825b10820a7c3bfc07702690c76108831d1362230c4e9431d93060b644f882110c06260c3bf87c30e8205544f1831d0cde274a3b8c21109361c044f844b98bba1ae42fe83bd06374434a3242118422126c27787111306285416e82111426522c5038603109a0c6a235c741210211aa18dc983142a180c25c84f684231dc424d84ef0636281c3858a150c06260c3bf87c321024a9c4f1821113a50c6e50b8983142a126c277831b0e151dc624d86fb13e1126e3b8849b142a20d450b884389be08ba41ac771093628548468a07106a284c97e87c120fe3f044e186d113e1126e4f8849b142e260c16e8843140e522c96f8a129087180c4c1884314262124426c41113fa0ef442687c309ea21962468352909b1d0484092d919064a9a424c771109209944cd48499306)) (q (ReplayFast.packedGroup 6 0xace13d82b292734e444df49358bca174c03d42f585ea0092167c1e904b2087203ec2cf264a01f2499d3511fb924be3e98310925b24fc27c457b9e0604e479d428980060a221aec23f10d10b2e8e4823d19923fd20e1c2f7173102a609881bb047e02a203ec4ef059e1f4c17684e125f6214c9d785cb017a06ec01288810386129442b831106c20b2c8e2835d00fa3fb404a435da11615ec0c68f0d0535070e214835d03850b3e1678be69253104c2068c70924b27ec3354881860e2202491c4f9240a0402167c2cf0192229695d8e89004d19ae70393571d750bd611f9250859f0b3c26684cb17f24bec270842909de1ae426383c5078606ec452866b0cca05f41af8f830916129422485730a2e03b40478922859f4bec167812d0ef10b3e97d84e1085224940b482cb059e0bd426383c5124e0d84012817f021d249e2148f830916123433a92e2924b4bec270842905da039c076831102fe058408782d31ea23e0c25291ef124715f448ec413284d24660f682248bbb177452d48a5a0e21d5c2ee870e8fdf07a412e821c837b3e9c0de87ee910f02aca1f483b847e0b5a3bcc311026206ec11f8778884f208c2ed918f0432176c36882110d42109c10c88230f7a20ea39dc2650e69109e4118843043308442ed88230e06086421346d58cea43a210cc2110d42176c41186f70e02086445286d5099e24645bb8b7b110e105c98a84eb0f8241fc55f81ad062a1cea48cc849082e052c64946d5914a2aac55386d509d6105c98a87c120fe28cc0d6825f0e77093c86581630cea1cec12848a594f62d2c42484171861212626787bf23d920ee36a883b082e2ffa36acaab154e296427ec82f082e13f210cc5db062a0864039830f10460b940f48bd3119a2b6c86591b70cbd086641182190a4a1b5241dc4cf11491b562ed88230e061a8438086f7042220ec5fe86d5120a229241dc2110d42176c41187030dee1c044248219062a0c3c17286b904f622240f59455123219d441d8836923309ec48a8e5921160aa441dc52b032e413c4b142198bb6208c381821911862ff410886a10bb6208c37b87010432230c6188417107630c210ccbd30d42084441185db12320c54172891d1236086458d491d8d42176c4b6830f008a046c09a84b0923721547c3829892331c0437b870312362ff442486d5120a1a5c18a8e5918622e8c40d8c34909331e436a8905109202cc48c491b8e061c0436a86f70d2e0c540518905109219bc48c80b31cb21a8c72b491998f631fc40d8bb4922b063484e82210d9a4e7a489d31521fe20ba485c1430201234672888b7862a3a023a6c3c5098d1b5646888b719191a860b585db9046242c26d86a11e961bfc3a685db194e1b54916851f106b2f14922474d92161a844118211106a1bfc7a588db189a2d6454493030e9a1cfc43585ef188523fe19a84a907551d0e1ab941e8d4323fc4858823042220d45448c5909b624445ac80b117be136c35c83bd098e10b43508b1b09521d0a488c3bd0d7217f42f3913090b3103c2c384a12306021442c83cf072523fe47f891118b10c7618e824c922308444858c4d02da2a24059840f122624440688e768e8716d43a18c4292270844411890b189a05b454480b3081e140c48880d116b239b42df93031ce21d343668725213239ca488cbdf10461ae48498c1491ff31645d4882312163134108883515122f7c26980b31222317447f87ea9223136c37a8c85045e2a2421b8b58921f0f0c0be451f877a44bc28f490d82fa1d5a485c173106b20d45ef4909816a16fc0ff4907810a3772482c4cf09962a6a41dcb8f180620ec53545b9921e4bec38645838bc6174403d4117831a09ec38b885510164b140f58117004914de2c185b90c6103fe29b80fe8e434da4861872091fb16d49ec48f98392456a47bc34108b103fe07f91b287231aec656839091e7133427b90c120dd23963a08dd091c3104c90748dd84ce301a424caa710922aaa46dc8db016a02cc52348db96d602c454d48d1882e4fe2424caa510422962411c8231092316a19bc3372489233635e9106917b1af465640ff8fba1e62003c0ff000d1c4e07f87128f3303fc3cc450d81fe143238ac0ff0e2922be0358da69047212441148a1886a43e244dc5bb1c4d22460138f50909305bc031483d9ca60c547424823907a018c41182111512212426c83bd11362d6496885b51d1e49149a780491121226e1de84d90bbe3a3c922934f018e22461a08027120232b425f91f890932a241088c4d26d21d44404874b0cc202cc0d985b50cc62d645ef8af505ce099c424486b810a4962424d32b031a4f9a411cc590422018c41e8a891046305c62684d908fa03c497b91f90be60d6498d8b59109202ac06380c1036600942da810d248a0f8c19b86bd0a45212660b8c4d23f217d4424482384222a2462c882318ba2ea42fb8c17189a0ef4459873d109202ac0d985b510b24d3c6214859810a5132424cc17189a0ef416e84d5260216d48418415224e310a411cc590422305c626931b16b21aec1de90f9085a2124063882309520d4a424c6bb21f210b41de90f3224e0d0c4114743810a10542c387430201033e0e480cf22da482a41ec16d00c51f4642c8cb88ca30c0c0b487d10a56131416a938080c7018c5ef80630ca220d64298c1484fb09740f482ed060e) (q (ReplayFast.packedGroup 6 0xcfc03e89710df605ac0b1849f09f21f0c3a094750b42009c18c842925761b4c375938920ee181423991690a96153422d82cb02222bfc9328a2e88e72c7c51b936916190cfe00d8095003613bc19f888d25ce2b4a19fc01b13fe25c400d85a100fa0c3c19f84ef0e0e369c013816925ce127c7ea847708e6137c56d804905962b8a19fc01b13fe25c403e801b0dee239c6d380ab0b4201f41878169155a127c7ea84f908ee1f0c1fe879f076a291c02482cb16062c1444d8afe821f063ca16401b8036043c03e830f04ca058c3f18885067e1106034808f031e00f411085d90881221603e87e30036058c087806904ca0cfc245c08f031e00f4110863f142e506424547e38036058c03e84ef021e01a4187826505c21f8c33e8475811e11d433ec18f007a087411082d10cfa0aa438381b50bc62b023f1c10f00fa099400d816303f2022c1878475896210c425287f083f301a4047818f007a08840fc847522ce122e74b91c488eb2a9c50b835f215a471217ac88502c61102087c4ef00fa006c17a8163021e0cfe252833e821f009c95d801b02c601f427782f5110a0c3c087844188821a24348834488834714156835f1551043e00d807d02d613bc17a8ae722b61c04544802702c62214187826505c203b444684b108664b340f0863f0b1a043c08893150f861d04220845d810a376a220cbef25a629da219c42913864714412835f088210cc1a242f584120a962148163122e2d1a104c42902c6245c0b1830f04ca0b840138107054a0bd455d820885eb009c347845d0e0d0a960b1816b061e0994170851503c2063c0c881b522b62b044668223054a160c104c6d30e0d041e4d791c5259a07842b68474803701f408382090916022404582f5003627c2245cb470411089e214928909150826973807d13fa01f40838209044e1294132806b08ee44dc8f7818f044218d42004227844e022c2ab4227861e0994113848b914a023a113c429031e00f4110863f11a50826083807d0fc6082426f86b90852099426384a50852122c1e1818f007a010c01f82270441082603e8209020d114689f84510db91f8e083807d09de1f8a452c06b00de3e0a3f1c2e104ca0c3c3838285041212942454285807a0a12245d137011e01bc24542858012063c3f1822126a6278a104c429050a00f43f8806b0412023a142c30f04ca0d84037835f06aa2a94142410780fa041c55688a4820f4b9c083445d89be1a24348858308ea1b7415281ed02f9041e03e8265020e129422a859714211156252820986aa0d82083c07d13fa01f456b8ae7110a0d1c27782651b4e2214013888d020e3e5c8d28e971525041e083870108520c3c170845508b611dc22e944f05ae082428a4ae784ca00240c7851528de076256bc07d061e099427789af091626bc2148acd0e0e137c56b4adb948e131a56bc4011526499ca0e4a9184ca00240c78a910a2a15c40ec4acda6be0784a0184748017002c4534abd84ca00240c78abc95830b440f682ad0d1201ea55ec51503b2163c87348a7914e1a7248dc18d123526be74b89ae955b031c5564aaf87362aba55dc2af055a15c486282d10506160c10f4aaf873a2aba453d3a7114d122e200912b22c6122a556c0c113e12aa6141834492df0d547cb49578322255a087c221044606340c882d1047e25bc0874aa7831e285c8c882209523439c23a49af88ea15bc0f0436188020ff48ff83c315210a161b0835f1d2e26bc1ff83c503f2166428b81db142e085c1428024935f0d844d74aa584ca2a948f789ae954b07e42d385e90dee18824d7c9af044111d60f0847503b12a4e0f081d90a923902113c22708b52a462b99156951310342098c1e8ef322b43bc821e94fb24d49a74a6ba5ea2d3252dc0f125ee27c423b9346948f05a4098808f0d3a02846d34a17831e076a50ac74b0d862a8c2dd8ab48fef4e0c0a487f69427143c7154a1183c20d542148f8322ca462a454ca07093a22a2503ca2f15fe2c1c3908b0494030b440f5945493fb0c3c0b449f1861e1a724f1ce830441274e2d483fe9387058c8d049b192da47ba469c1690262234c0f081db135f063c04748d3a2ca234c241499ba4ce18824cbc51b0a2d260e09e8f3a92e30c5403e465d8986197416b48c1898a512401347f18fe22304242496f885e19749e7807a92d7105c2068bb692d3105c2068b0c91bb164c46e4965871e0e0c6f34961951e31a4a3492d892bf102c40d495d89764ca24a7c2e7031a099c9fe93a5129d256e2dd898692af07b403d495386aa008491a8556929f0b9c998494b8af215b41d8494386aa4de2305c11b0c151e1620b8784927f105c2068a9e88eb15242cc431988ea0c6242ec1e919811fd67ee8ead01ee378a3bcc04722b51a2e19e83a88aaf0d5419f81bb01ce4d1a1fdc043227d03ce70880f31d010c261de83fb24aa016203ec07d27910bd617a80c10049046635d81e9061101f603e86bb0852138426383c507861fd499b860d25764bec176830b0ef24d2434e81bb002a0464342868b0c0a3d440b0855723de22144b0857c8feb13bc03e86bb0852138426383c507864bec185885d0d3a1de434587f502323df4388817d09f51de63bc84b0925f0634133907a856710e415940c3882e1034628407d818601f497389dc818701f44e685cb018624ba49ec2d12625) (ReplayFast.packedGroup 6 0x2d848c68c5485f714d458541a18342012c0238b0a851f0bec2778bcf051e1c2c437817285f713bc388817303b721bc5e7407da2fa183a00dc1db1c760782005c07d0016096c17082fb00360c5a17ac9e916da25ea00dc01b281e002a087c4a5234101ce099868f0da5006e03e800b04b601cc03e800b09de10a417d825b03d20b84535816b01e24e5497b831f0c3a185c383888502fa137c1e286dd11ea1a742f184a5031e043c2cc81e2801701f4005801b10650a16840866a8037006c03e800b04d2008414284a505490a1617e8095031a0a1442b8131011d0a96214802112a6155c1aa86390cf9006e03e800b04d20bf40b582a505ea4b9c099801b0df6276c301849f08e60abc33a939113750bd6099894925ce04cc22082f4854b0a9400d8990854b127c00d807d00161bec0b589db054a180c9a692e30cea10a443985f500fa002c00d80272576277c36784331d2e0fac8e24433804e09a417e88dd08ee058c07680e7091610cc573802488ef05a423b944f142e44dc0f046cf84d23f52342c33d27e1169e2b7848288eb0104142445589822092142c03f10aa3aaa005c28508ea4234005801b00fa20342d342858036002c4cf898f11ce127c22a82851345115635d8454811b2294046467da7124a22046d289011919ae7cc88e488eb13bc005801b08ea1c1c35c92bb0b4f267c4c789991346132c4af447580fa1aec37b8455a576006c4cf89a11332127c20585bb09f21f0c84092a7227a25cc4c88661254604844168c8e867f267c4c7881b13450a9617b89bc850b17dc4334209a61a20ea005c07d05c209940058734837b1afc58e410785c21cea005c00b054a002c4b380272576002a014c35527b625bc895899a801701f413282e109de0bf40058029026606f4083806908e906f6014813300fa002c17e826505c213bc33e82088053002c03e8163005206f408341f99442102c50741bd80d22524047410789de01f4104800a80530994014808b03f100a61328abd020d002e03e84ef00524b9c0de89f100160f1444241bd84ca0b84087833e80170bf40b4816b25ce09941708707001602a40de84551599002e087800a805301f417e8169026204b4973826505c213bc0f6823f00521bdc142433f957a2a42142c18f04ca0cfc50b81d9007a08842448284867f3a5ca0e8400850b063c50b81d9067e022c4cb8598805305a40968131047e07ac9738707050a229a00dc07d0052006c36844799d5203dc6ee402988f211745a3802888f300a44b38b46861b28ec59085a725b100a603e801b05c20bf418b807d04ca00a4186802902c601f400d826904ca11e22d3cae5016628aa23cc9691e7604f4703402988f201f4014826527b6025223cc07d04d200a41ff82fd04ca05a40b584bd00364344200835508ee27ec335821522e622a2221c59300f50cfe2d3856b0c661882186c45d01290b362a5829a805301f4170802900361cd20afcf031e7604dc7034029805201f4132826902be11742d0415f805201f4132826907f2035c0af807f012a01a40468043075212344b4892c82bf00a41fc833f00520fe403e8265087209a400d89fb1c0e41247dd9311204900a6014801b02be01f2151c2ff109506f64b69113007a0f1446f808e82130be446640d3804e4a8a05ec9331d5900a603e826500360b8405e8029042a3024221402980fa0c3403e8269017a447c06982e10052000c973816901520b5c0968197050d00a603e8269017a447c06982e1044a00a400d92e702d221a409687bd050d02f603e826500360bfc7c586ed037a02f4084807d04ca25b4900801b02d211e4240849f1c223ef481580852339042600d861300fa0bfc376860505c2034c35d917b033244b4112854b0532048c34e40bd8c26006c03e82ff0dda181435d80d305c20b5c166820f017a04248fa86710531042603e826504d2006c7c582ff0dda1a14143810905461b3c4b4857c859b034c03e82e10d760bfc16b801b04ca09a42e586ed0546223a069c20303d60b34168807d05c2034c9d5869c81a7081c0f6807d04d2099400d82e10ef245f488f862124b615cc604801b0ce6034a447c949012a24923bcc07d003609947c58ad28a2b096c0f482e10ef106de0db88408037006c03e825b00e613bc44d82fb03d20b84a0780f125ea1c1c32e86b922f621cc00d92f7025a4bd403e825b00e60bec0f484ef1136503c3838869050e144c07882e10d7245ec18f8a6b1c82223c52d818f021e1452447c88f1109226e00d8b9100f9221635c84df21f51f8e35d84c6815305a4096869d078a02a2244c5431db50d6e1ad856d0911110e0b592e715ca2bb4577872114550c661d883ab0a8e200200dc7e3088601f4187831506320d5400d8401110a18d40b4911b1c623d62442c4550631110e22187e3863211760b1894888870c641aa8455289e0cfe25283b086372c847bc8a3a863301f4013845d0e020c644fd83bd0bce0c6c2fe431980fa117418c801b067e025438082e102c61684013849f09f21f0483f87e3010a15f46fe844308921b7487d85fd1b7a0fd416547e396062b2c4178b0688bb1174277801b012a0c6438384ef111a009c95d8413081a2fa222ec07d0036025418c897102d61172239cebf288e471222ec02725761174503431980fa006c04a86f7003601f437d89ff0036)))) (q (q (ReplayFast.packedGroup 6 0xa36437849f01c2002c152832301861014245828d051e105c27c87c30e8247b4551880d15410a365b78b7116e6105c16086f70bea0a3459c8aeb0b6a19b2245c00b0646034424584b50f8613e449f89fb0162129446844b58e8242048f6804f153d122e5b9807316911016507807313c10c8e24f82f709d61b7c27a934d0f86122c2fb874116de47b454f42a5818605ac06180e100160344a1a82a508aa0c8c5b98aa3033602c472d826b16210c8e1528455080a002c1914455941a0efc4e842a580160344a1a82ff08aa2dcc551849f23da02c43a08bfb0f8613e440184a5054a3a0222ac323080b052c24f939114f219d4099883714d10c8e24f939116922ce433a8133106d0bfe24f8a0f130213ac4f084f510322742147cc87101a3222143c5f71071066e38086fb1915038606180e10336102c20682ff050e287c331816b130d0a1e17f819b081a038406182871392198c0b58976850f0bfc0cd840d01c2030c14394351446198c0b5898a850f0bfc0cd840d080a0384265828f14060d5417b849f10724e442fa8675050e27a217fc19b081a102c20284cb0186002c4d289ad136a50d44dc82f706aa002c24f8839272217d433a89a9050f23049ed9449271204cc22a419b81c2066c14382ff064602d423b8bcb0b7e2f2c265849f262a481c3e18aeb01ae1e7c2fa83d7076a0ffa23bc4cb09690c8e17f828701c20c8c4e442ff850e066c00580e1134a2cbc5988c170b7628f498a87c3210244f4591866108521384090882d13250a1e061816b018603840cd847710b20a1c005851101a2127c05a918d099613e490387c30f8e035c3a0872523da2adc55982ff25864b9c33585bf26be08ac725485988ee002c43e8b83262a127c3e3873f0f2e1c9442c8b6702d6034452680b325aa040406b807f094a22dca11487d82d6127c27c87c30f8e1d04840872526d2292c2dd86310d5a44f223bc287001602ec23b8323143e10dc0b5898886470c8c83744778016132c4db89b513724c543e1879f2102222c4ba89a7085213842e588870fc50a1e00584cb09d6206c27b87c321020a1c23b8873a31a483c0b58ab288ef2e0c390816b14950a1e50f906f1369066e143800b01c2030c23b9435093e1aac0cd4477893e038400582870dbe11dc27580c310e6483c36d816b14bd21ce0b58867947a1c84598447788ee2722145c4f90f861d04145482593521b6c4f44287893e030ca1a80e102d613e43e187410016132c1438825153a47b48c68ab6904b13e43e3873f0f861d0426593910cea20942e491ed231a2a02412c13325ce20dc06b933f0db32d042eac74126d228fa2e4ca410e422d42143c4f90f861d0400584cb107613ac9c88675050e04cc41b89a705174c0c36d8988850f26a44f4866312f5066e5e6906f166503a633881230335038624f80c30516209426580e1080a10340058803135a13ac27a87c30e824c0c0b5897e81c3030c0b580c310ce1c04412800b01a2038405c8e7681c3030c433870105ca137c36c8665219217542e4807b077e03a400586b909964e4433a835f238a0bf4096813321f60a1c1e280e081d303a4437c16b018503a627c87c30f3e030c433870105ca132c00580e909be221448190c890cf127c433828b13f6002c41280c302d602e4068886f10ce0a2c4fd800b104a02e40688e4e90cf0a2c4fd84f90f861d0400580c310ce05ac06887a310e643dc437487389f21f0c3a0800b01a21e8c87b8e4e90cf0a2c4fd800b0996030c40d816b01a203a4433886f862a39da433c0d101d2393a425ca8326062d4a145c00b0186129414547a3930e4c0c4da428b8852462c4a484df05ca1ae417e812d026622140de83c503e606ec16b833d0f464c341458452888311044bb483b931626e4419c49f126d03a607480b3016a28f2074d29d12ed02e6074898b017226e23d1c4df0f45209640680c288a30134228480392522812151c3bd14f9045e1768116818b1294062407da23e01f2146c2a321a10a2614682888ffb0b9c49e477985a221f239ec2f91111177617785dc884f002c21344fb873249c2239c069240111760f4880288670c0444a42e384c20b8a15ec369113d00a69ed80290ae622d2061c473018624744f784730186247420289ec818713ec23980c3001610cc22e840d13ee26ac147c2db0b8a231a061c4fb08e613bc15e873d001609c414780c30a2202ec7f7473d89de0af414792de8e5f0b7439787c288bb11749738c128ddb04cc4a446d7899e132c52b467d801619f44f746d398ca19ac5af468f983641bc5a24477934a270434789ca88e713ec9d88473174e2ebc00589bf164e11dc25ac8f320de171425a8ec68a6b0214496447389f64ec4277800b08e61b4c09992e702e610cc17b8429124e13844a48890886710cc4fc4473801613ec27782bd051e11cc7be92df13de27dc4d585f50a6a27d227dc4ef0da604cc973817301ce03b427386b9085205fc0de882510fe13ea369c47313b91b4605c89aa8d3b13e43e187410d3a304a367c70f0f791a769b38a748d1f13ac479467d93ee23cc4d5466d85d619b436b466b8b7e18b229ac2db0ff911ce005828f0a6a11ca30bc4cb0e7a1cfc3cf87c721d514d63de8bce8917282c50785f7138111de59380b5174d11ce5a28c1b182646345cc4441a6062692219cc691762) (q (ReplayFast.packedGroup 6 0x26da11bc859046e0bd4205840d130e24c43e0907f13ae213420242f585ea0bf4061831f03d221a414fc0f1053e4bda18fc859046e0bd418f84eb0926132c27887c120fe1f0c3a086e710fe216a373c859046e0bd418f84cb0d720b8444486e71036294438b8a01144e1cbe1328915020d1b9e275849309e21f0483f944314b90c7e26586e704b613ac24984cb09e21f0483f831f0f711b9e275849309e21f0483f87c30e821cbc22e8405103626ec41e85d982aa04443378846880b510c4e342f5846e216417a840b081a287c202898685eb21642758493099613c43e1823705c21764435825b05ea1b9c4438a808dcf096c27584cb09e21f0483f87c30e4225542dd86e690d7132c397885b0e4230f440d8ba090b7255440d8a528e5f279c40d89bc8bb308dc39785d88dcf420427584cb0d920ad4373831f8bea0c7a397c25b05c213bc8a5451584b614522ecc859046e17642758493099613c43e0907f09de1c1c443944305c21cec51345d989d6124c26584f10f860b842ec825b109a22144bc45d989d6124c26584f10f8241fc3e1845d10d6061c42d445d930e206c4bb4237a31e08dc42c8493081a13ac26584f50f821f0c83f940f10d61d844374237a31e21640618237281e117228ac1e91e461ee415a85f50062094c2da851488bb13ac24984cb09e21f0483f845d0f8241fc443872e88bb510c4de423785c2030c43e81e9021211742ec8291046e06e4396445d909a07a413482e105fa22b43e48515043e25b45ea82d708ba011c900829f024a15f2444c4eb0926132c27888878f861d043e0907f10fd22165b689d890fb2164265887d09d6124c27887c120fe19eca218a5114be0ab613d819f0cc23e14513418f8446088416881eb031e14ac156487d84d213ac24984cb09e21f0c3e0907f10fa1d0443fc83d259121f6170885b10d60a14437d44312ed21aea2189c88383035c0e0485ba88626ea42cc0c304220864206842701a2236c73b483d856a3c8a41dcb2f20de2f2a416ca8111e62902397ca53288629ea202c72f12610bfe24c80fd8cf64e42061c19b01fa030c97a8c12848b214c5ee41dba102013a0cdc16b018603f40cd824505fe20b420b81db080920b60ed8a0e85ff076c64442458186066c07e824502d620b420b84eb00164bd441d424582d603f406186df0c060bfc4f08a0d13a21ae4122482d89d6002c0b5848a8cfb282c8f68b6e89172a7c50586e516dd1156860804e858f04443378b0e833705ac061826303364bd486f867d058e024a0cdc19b018640c407e87012896115497a915d1511066e061903102d6066c202c00b01fa2dcc507849f080a2a8c192c32509f1066e061819b09160b94574448b89d6030c131819b02d6002c81880fd2896115424583271075122e59c920f14d1066e00580c3206203f44168b73141e066c24f84cd09f21f0c3a091ed091520b60b58701289613ac00580c3206203f422a882d10772d249078a78905b13aca2584f70f8241fc3e181330626093c36b920f14611b5e5b88a45030e2ce222ac2ff08a919f607886d68c2f137c93485ac81fb030c07e81db8c3e076a23bc88b26d226d2146cb51169e305c52041db81e23a6207ec0c303b603f4205840d25ea279a07ec47701fa076c273816b0d72002c277870f20e23d042a585ed0b5243ea07ec1db09de19f441d8173018602d4005882d10660a3424f85bf262a185c07e87c301ae1d04973884a905b02d426584eb0ff6483c3e087c30f8e41fc3cf873f0e4a20b42758a37107a255241dc67d08ee13bc0b986b90016030c41d8b43048a2d4a41dc00b01861fec3e0907f107613ac5208a25107b04cc127483b8ff61f1c39f87c30e8220e6059890b24c919f623b80c309de19f40b980c30016132c41d84eb09ee1f043e1907f0e824c0c4bd8133049e25ca33ec6b9001626ac4d389a9048b4b9c099873d048a25122e4c0b5099220f223bc1db018617240b588390cfa02d423b92f5183519f64fc84eb0cf920e600592f51689172627787070016144406180d10b9220e405a84771d0a16fc97a8c3c907320ec275849f0515172600580c325ea1efc2e4469da0a239dc87b80b30b7629320edc1db081a030c97a915d13bd076e41c869d10b205ac0ed48598016216c42c816b18d227e405a847690b3002c42c485b90b205ac5b04859899613ac27b87c3210205ac347469d90b2002c41c80c30d3a098c17287010e69216641c800b10b213ac05c93150f861d0484085c9064641bc55b4859899613dc3e187410b9223cc9818a808b93172454e883a8b9317244d44839a5ea030a36cc6d9134d1a7624f869c905b16fc1eb80fd0c5a0ed406b85f507fd20662fa82be90070c048a8476392f602d452046fba6062d0236bc61115ed1aae9818b428cd7102c36d453189d623ec37044c98b7e3b7a245c16b15450c8e96c9303170d0a360b58ab481c31274298886a8187030c14680e102d61b5a070c0e100160a3459489c10186122c5db896b06462eec98a87c30e8242048f6804f14ae216c5dc448b81c20a340618323286a2eea191c4eb01c2002c1468b291382030c24f921502d6295a146c28d01c2030c191848b02d612d62678603127e244c54f448b82d6101626784c928961d8c551432381860384146816b099e512c152c3bf14d10a3e20b86ab009d) (ReplayFast.packedGroup 6 0x8ee10189dd02d608ea101c27910a6080c9e441b584f60c140da427da1021d047774197831a1aec173871703d60c1413d93cf0332065c179852b26920acc96141b59f0a060434681b52205080e0b580b904f204a410186f728260fa2101c0b905ce20fc265849309d213d43e1908104f61aec38b827d04ca080c14a866113423de44ad86c284fb0b9c05c86bb04f6132c24984e909ea1f0c41f87171402420413e8989130e16ec36193b512e509f6265849309d213d43e182e7050a26840c68f850ce2278a11dc0b9018608ec108427982fe098e05c80c30422273411dc80d099613a424984f50f8642044bc89d9111650d44eb41fd83de200a0b0c4e102c21d1c22d41f9860e03c40fc92f6834320c438b418b84f21432094c0c30421045e0c682ce8173132c06180b90bb648ac249818b13f2103427987c30ed21e7c11d8c67034209f4094811716c202d42df83d503fa038438e41178d722bf408b8c1c8343132c24981a0847702e40c589f90996030c2ed8493245610342798263047609f45b080b50f8e1cfc277810100fe22343de427d8172062c5f34263847602e40c5948517cd08ee26580c30172176c249922b031606864fc840d09e61f0c3a0896117ce214c60e418b817213bc11d818b0d9e09f40c5c23b0316030c05c85db092648ac26584ef0e1e098c4e6840d0ff61f043e187c50f5e1e7c3918b35016a4f248388f410cc216d4043854b07aa0f5c33281a1096e1a4c33d86b308d23eb41b6871c84c7124c131840d04ad098e4d589f50cd627da11dc18b018602e491585db025208ec3fd87c120fe098c18682f5060e214c33d86e10bea2b84130937d01e24bdc925811d05f50c6e13d87ad0a5645e217ac0b90252098c06185db0926132c17a430d84c609f6094823b0172062c3fd87c32102214c3474263818602e42ed823b04c62f3c5ad8ad484af2cd436d8be4847704a405c89dd10a6273211bc9ab260625f20fcc1e904ae439411d8077098a18920bfd2fb09c205fa0c5c129018602e4277818b0ff61f0c84082370e1e07e43de85db0996124c4298c190cf6306c4a692e283f302e406185db03161fec3e0907f025209f40fc8bcf03d2139c181886905024bec075865084fb08dc06180b90bb6062c3fd87c120fe48ac0fc87b91e4617d415a827d1832522c60d427d8172030c915865f15f2522c57d42378252030c05c85db0926132c11b827d05eb214c33d81c325c5098e3fd87c120fe07e20bfc65102c603b4073831102fe3e7a11bc0b903161fec3e0907f281e030c2ed81f9a8862e2a0c5c1290996030c05c85db092619ec0c589f50816277429885f70b7226fa0c5c67b092624e413e89cc82534f2405cc23702d6030c0fc826301721034265830d05ea0c6c55a8aab1106293c2748493277e16fc4918aeb0f821f0c3e3808301021ebc3b4879f0e4a07f41eb83d50a6e18c40c583b70772156c3a9913b0e2a1c4c7bf8679025211ba18dc40d10662dec5c28931182e1f0c5c387410cde49940888b0f10950c3605c840d05ea0b7c1868aab149e13a44798ab714761c041358734861b1efc1df832285eb103453987bf0d55098e26581f9084e124c20684e909e61f0c3a0826305ea2f6454182e124ca0444577826512361cea17ac263099607e42138493081a13a427987c30e820b8417a827b061a099439d872f14023e32186ca3b058e499217ac4cb084e124c20684e909e61f1c39f87c30e8229cc206883884c70bd426581f9084e124c20684e909e61f0c3a082e109de1c1c1318107061a09ec18d42f5a31e132c0fc84270926103427484f30f861d0417a8a8326d230fa17ac1f9084e132c249840d09d213cc3e1874104c64204170827b0636253c0c68f850b6a0a4c33081110d86499455b426394e64da460741f98996030c4c5821112621f0c3a09081260626e41318a211116288c4f580c30422276c35c826303f20b8438b884d14021cbc19f4263931624c43e189db04d2463c170898b050a288a11bc16b046d08e61e68da0846f08e4172823710b2124c27584cb09ea1f0c3a08263081610343d1870105fe2ba4220426390b2132c11b80d10186098c17a831f0ec628ac22e885b04be1a5c33d8e5888bb1c0434b8c56863f098c26584eb092613d4068831f08ba1f0c3b487c120fe1ee4a218f230bea0aec15a8909146e297412f824f035a2c4a22ec4cb09d6124c27a87c120fe292c40d8a3d01e228f43dc881914490c7e380851d05ca1c042bf8a2484c7132c275849309ea1f0c131831f08ba03c43e0907f12f61ee42fa82bf12e50c7e4bd82e50e0215fc4b942638e820b9435c9303134e26a413d8717077e19bc58d82950b5643b211cc23710b2124c27584cb09ea1f0c8408239081a098c4ba906f1311098e3a08761260626da11cc859099613ac24984f50f8241fc3e19081046e034411c82f5105a098c288831f080b1724526431f89d623cc525883d2211098e42c8237063e098c2758493099613d43e0907f05fa101416f84f10f7228e42fa90b1049d13c613d891f099613ac27a87c120fe19ec3dc819f0bea19847d58963023603ac9258024880b13ac24984cb09ea1f0c36c86db14e10c7e2758493099613d43e0907f0472510c27588670db6297a17ac4cb09d6124c44384f48473132c27a87c3104a0a2c4d389750472))) (q (ReplayFast.packedGroup 6 0x3c8c3dc8bd1056a17d40ab81f902c106d60da8187023e05ac030823b092613ac12a84af099e180c25a8a57082e19ec27c87c10f5e4b1c236425580c208ec17e82e50d72095412bc27b0e2e2c6c33785ab052a085c8764255a77e1f0483f882f092613ac5c689d10f7217d407883db1672485415f8a30848b137c33784b284772fdc54f89310f8241fc275848b109a510c5db41b58186047c0308c7b02d62a6c48284eb093e13d45f987c120fe20bc5da884d042248545b54187830e4ec40c3816b2895061e030811f0186208c0c381b5182601846298061277e1f0c8408c51009e05fc5ab41b582d6061e0618061023e208c9df87c120fe1f0c0c38c5318264204628882f009e2a1c5ee8ba716ae09ec84982e7000609f20c3c0c300c2047c41193bf0f8241fc3e190810e82061c53c8c2d18564b643d592a7105e02ac5a485b5115a2e6a0c3c061023e030c41193bf0f861d043e0907f030e2a84643815b105e2fe44268bb8830f0bf403093bf0f8642043e0907f030e20bc02793bf0f8606d416f827b0dae21347bc8a56836b4efc3e0907f09262ce428a8b8c830f1d0454f867d05c2061c5fb419f90a601840b58bdc823f047c030816b048a304a08fc061023e133ca2582a5150d062e35b82f727221dec33f8681031505864f080b11691056e5b891ed1419047e030811f02b6058435c93bf0f821f0c83f8741077e31545438c13288609ec5d3941116ae47b44f7416182b64efc3e087c320fe1d04840816118aa2a1c629944325b24a9c5d380ab0b6a154c5ab931d13dd05869df87c120fe124c17e82df02c22a8c550867b2886067c53c8a570cc209ec5878295123e258c08d828903de00920b0d3bf0f8642043a087c120fe124c0b08c8b25a61d2c0888661161e30ba0b0d0810e823c8ca2182b502aa055c08880ab02c22ee44268cbd14190586018874b0b6a19845878b9b0aa62d2498e89e082b7056c5fd93bf0f8241fc79182b528861f0c3a0849309d227445348157242a2e3405585dd1671056e9df87c10f8641fc3a0908114d22fec5fc944305ba2f740ab8bf9171a02ac95385b5115a04a659c931d13a1047e03080c318fe31340618061153613ac24f84f5184e2fcc3e1827b05be3de41df8c7c81c3099475040d985c220fa05cc52b11010206177808081070c2c18e92c2810309ec9e781b480c30bd405c8129081a132c06180610bb6127c27484f90f821f0c3d7879f2792056c4308c85010203c430f92f71ec2049c33a846f08da0d2425b842308060f141e18083016a0f5c2da85bf0eae19bc5f1408385e2020c36685ed02c24d8c08f870c81072c6c59a4081818602e409482f500c24f242ed849f02b6218420684f90f861da43e0876f04e202042fa86190c2624342da91f30bda2bac2a78b5d175a02d40f3892315f207fc03f82b521c20772040c0c3017204a417a80612792176c24f815b10c2103427c87c30f3e1f043d784e909964d2433a823b016a0384903892301ae020c04092c3024e11b425b842507ae0f4c2df85c323f624845d6878101b21c4a11dc0b92692030c09482f500c24f242ed849f02b6218418582f1166a172c58d88531d46021c839869882b7103427c87c70e4a13a4277815b0a221c447be90d30bea09c43698fef11e60a2a0adc40d09d2015c12b406182d602e440684cb017204a417a830d0926103427484f30f8650d4061823b05be0a3407890d325ee3d8418a815b04aa0b44030939a851b04a405c943505ea0c3427484cb0926103427987c32102034428882cf0f8e1c943a0831f051a17d419180b31c9e0c5434e432391da1012167c40d241e1722146c12901720bd4a1a830d09d2132c249840d09e61f0c3a09081063e08ec28880d10f8e1e5c06184ef051a0d9c0428587072612ac194884e851b50d4146943509d2132c249840d09e61f0c3a09081063e1f043d783230b760b3c20243238d760b7c38b8f7d269250d418583230cc219c436182f3080a16c40598ed51cf50c8e13d867505be258c42b8127054e0c54237919d1f610c7e206883b10e6292c9b48b82849301c412481f326b24b0a11dc51101a242043a0840d0476101447985d4861b030c406882285eb0c3417a831f064625445e7432389de0bd40b9431f85ea05fc9e4430d85ea04a421380b909de0c343888f7d0bea05cc0bf8c1b0996124c20684e909e61f1c39288ed18310c369e4805702fe2f3a17ac0b9101a05ac05c94350252030c17a830d063e255454084cb084e124c20684e909e61f1c39287c3210216ec361862d0cc217d49a4877326c617a4515826512b10c7e17086bb0e2e080c0f686710cd208c2186d43514de132c2138493081a13a427987c70e4a1f0c8408a710b760bee36186ad0c610bd617a812884c70b8413142f58996109c249840d09d213cc3e18741059f499405981431245098e0cb86a484070b840cb8f1e8253080c061826302520844167885313b90b3e26584e9092613d43e18741046d0a2e2dd8b5c8253098c10180b91bc205ac05c8129092613a4a1a84cb09ea1f0c84087410f46102c145897508ee26da142c2490509098e131827982d6273211dc6fb033a4a9a101c203047609e44ee42b3a866076213cc16b0172378406180b9286a132c108849309d213d43e1908104f10a163b9934884f325ec4f4888b13cd) (q (ReplayFast.packedGroup 6 0xc7c0b94071810213bc0b981c110a60ef435d84e5098e30ec174830b00e2039c076815280e30c2c9619359021a204c9e886130c3207cc03890730ffe29fc02c41c18d760bd20c5c67b182903fe248833e81a70bdc26792e3269a19fc34085f901fd0086010818b01a60bac35c80810e3207040b5898b156a127c20b93150f8e1c943378b1b14fe22f42da85cf00f62bac3188a3b0bea161c14e8a988383034c0c580810e320bdc0e083630c060a1c4c343638102127c38c84e3064213ac17e82eb0d720ef426384230cde2c6c3de842d0b6a08643c294431022255433d90bf04f611b44b188b8838305ac0c5c0d309de0d8c04040d38316070406993c887cb0c448fc40d381a6208c24f80fd099a214c60d41c183162a3c04084ef0e16127c0698c690382319c2668823277e1f0c84084cd077a4e745b082db0d9216d41dd8647269e0f568fc8817235d07064fc828f264a2d820c5c18b03820f54040882307b7124c33d94432722204425790bf1caa0d241ebc3bb235d0f5643c80808383062c277870702d6076c275800b020e208c2499443102a1e940e0897283b7020427781db07a907060e084f883b713ac2499443101e205484087a509f207044c38989009e25d20e0c4170d0613d20c5c18b03b6020427781c109d20f561908062838313bc0b583d513162adc44684cd077601fc0e091f883b7062c04083210102076c1eac16b1316104c1de88bd07762a648d78497269d076e4118493010213bc1de83bb1ada41048fc91af00ba12ac1ce81630af9062e0b58ab513162adc0c5841709d24c5421387c303b6293a0c5c4ef0e0e2ad44c58ab7198e293c0838a3a82f30ef495d83bb1d1e4dec5e2881e8043008408f40ff89d6133c27a87c30e8248549b484eb099e13d43e19081269a1adc0a682dd00621b1c0bc80fe8043008419083d506420f5c267818b0cde2c6c3de85b504324ba43e187c70e821da439283db05b2079c0aa811127ae07ea1edc8bd05d629fc58d85cf00f616d433785fd0d722e144dc841715d618c42fa858715862da414ec29d1202438a0c5c4cf06420f5c41192e90f861d0484084dd03160b7439c418ba5d21f0c3a09081031613bc5c38c690e0e041c590418b8316488c0278a2087af0f5c3de849304310f5626783d50f7a0bfc10c43d78926208a190d2bb004e031606289488043053c01084cf10f20c8441183d507ae0b7424992e90f861d0484092d921ae1b221ebcb8718d2177c13483bd07764d3c8fc91af102e1922010c4b900410c860a781f50042208c1eb818b05b2133c26e849325d21f0c3a090810a4e4dca0c5c4e90642288a082c49305ee1adc0f382d9099e0534974934d00621f043e187cd0bf217043bb874102f2062c082815487af053c0fa802107ab208c24984cf01f90f4e0308bf886c70bac1b141aba91a046c08681aa877718241de88bd097e060c1a0937a877322f434c43b7825652321c9c39111a90d8e33787bd0d8a1c3a1a2cc4f120d0bc616882e71ef221540c68ad084031ae427383bd098e0bc41008a7f117a10b4188805923f10cfe33d92e28043138c17593e1159e1b14010851f064700f48c0431fa64a0202069c0c30fa630ec06183bd0622259c069430da77e018a17cd2bb0bb50bd695d808085830b04167c2cf12ca061a167c37d07120e2c6f542cd9bfe4fd41bb8df085834e3c6fe42bf809a0d1a01cd37f00723b2c09f8dae824b002409242a5868a12fc3f4428d8776001a145c2eb27d10a16a0b88b484ff199c300427d8f42491212bc5cf0bc20bca12ac2d104fe0f9211dc1ed27e5088e2148616833306641b18ab08033006479141a5881e06920fcc81707fd06d626b8456834b3d3425687ea833f129c9f8419d8d72243c886418f85de178c2a286dc830f3ffc81b83851bfd06067e58e5b07963f720adc9e305a20b3208bc2e7022d02060948081030d04a6094808100c2304c0b584ef0186018c06c808100c2512c9df87c321021d0424984e9185a29e44f0921525b24b4c953874b169202ac08885b50cc24bc4572415391260a140f940d980c22f44040c19f023e018406180d902a6056c543818112621f0c3a084cf031e056c35d82eb0e2e09ec0408b5705b205540888b1b0cde16ac9fd85ec8103056c182808115e5063e37985b31efa4b84303868705e606943364181989a056e35d82eb0e2e1bdc16092e10b5e1a3417981810cda153c9cf415381b201845ee8129901a047a06cd3c92896047c18286bb00c2030c41193bf0f86420409482df04f61c5c06c81531542013c522820304c64f3c0f581230ce214ac179883682a7188c16f827b0e823de40ad82df04f60c140cb820304c64f3c0888153015619c44f182f3062a4b8206cc27b28960364a1a8a9e81b30b7c3a08f79190e03640ad4129823e512c061806110464efc3e190810e820c145348bf925b24a9c05585b5025206741708ad904ca063c11186570d0e1a344ab41298e820364094411f80c2058462a806102c230bc0b08061023e06d417286b905f2095c5fd41b5818601840b08c7f023e322c26693bf0f861d04840816b15462854969866102222c3c5fd418780c2304a0b0c161030e047c03084ef0e1e1ef45ee416182d6030c030811f036a309c6158161099e29e20b0c06101864efc3e087c320fe1d044178a791736) (ReplayFast.packedGroup 6 0x3c8c7bc82b50bb22cc2048ca61147a024452c8a5f1e46294c3de8b1b05760ad413d828a80c713e420b8a5d12622efa02bc12909de003c190806302d6015c06484cd277e1f0c3a0908105ea1aec0ec8a528193003c35d81d91741015e277806300ae271c4e489a50c0611549df405789de018c2498057099a0364048ca5d051e28f202bcbcb1662045452f404f80422e2c277804f02e5008e01194350046008402b8b8a8047008427780c90046047c38c8b95099a05ac5288879171e02449df4023823e13bc38c832100c613a406989c9179a124c5d0816b14be133c498921501fe1f0c59882b50e82177c134815500460444178873c81a7133427787190642018c0b593bf0f86034c2ef826920fa036e2498a610cf60ab452940d3899a4efc3e190810e82124c27480d325a61d2c0888661161e26f490a8b2481a713349df87c321021f0483f82df147a29849c687b90cc2294c2fa827b076e258c1f240c9804226fc5c58bb101922c9c08f84ef264d032624f84eb242a2954027c853173100c60308bf680430084018804f0192034c30189cd12f2020463189d9084e03669df87c30e82420417a40d3809e008401880c9084e002c27780810926034c63180d90f8e1c9406d80fd1816105c56f8265022616d42f285d315d618c42fa858726922fbc1798fd5155e46ba089d175268612ac627890717dd03f6213808118c603643e190810e820bd426684270102318c06c87c70e4a1f0c8408493001613bc53784171452099407e85b505f503f68ba934309560d1453340db806250d406940d9a77e24c42668a7081a7013c01080312792032613c80d909ca0324985800b0d42124c176830b0d760ef426392fb02fe1c6c02e843d1202313c63b83ef2266508a027c031004213bc07e80d3134e180c4e68081001e2764a1a89d7009e201c3d283210619034e07e8081004200c427793c9001e044c190806309d2124c06980da822700c407e9435279103f6010827902d6008401880fd01b22cd45f1849f051e08045f240fd81b2139435d87d0815b02b453840d389d213349df87c30e8242041248661015a4b4c96c92a7022202ac13740ad947e331c5374031804200c40698427015a276c30182fe815b034c213811301fa303420b811f015a14945ec40ada62a1f0c3a0811f14e6303c96c80ab1d1202b207ec2f709fa03f4537411381a6109c00584ef023e044c5f38a730e3224c4607809181221f0a089c3db023d03f626780fe81a7002c350810501a613bc08f849302d603f438784cd211a2f92069d39d023d00c601080d30062044c4ed8c0d168629cc08ac4171091044e17b81130c060a1c4eb411389d613f459f86e514dd04160b58be6806305ac08f80d300621ae427782710e1e127c7f39071077a3b52018c0d3004200c408289db0c06275c17b8286820b04146068b43181e4c6c539410589d6076c26788210dca2cfa018c02101a609e40108031181a2d0c607849f051d00c6010816b166a46245f28be3093e16f401840d38042034c082811f02261c644e64113823e1c645f38b3502962992082c4ef023e04544ed89a712f227640828112822b047c27781151686303c539849f25a248542da84e902f2018a08ac49f05ee13ac27780db099a13d43e0907f1e46044e43c806281b729c490a8b4081a70084069816b17ce485c0b040d3804205ac5f38be505ee058426680ff10f22f7a056c11f09d2009c0f99461091e13e43e087c320fe1d0411980d3105e23c46078a730d6a1334969881d0b6e0534a3084f90f8241fc11987c70e7e0f1c87c8423054e0acc08a8113015a036c1468e9c81a7303453780d318150acea308518854f1274a3084f90f8241fc29a823284934e343a58a3e83e72a5c0f9423393b620bc4eb41f397e2273c4108bec8337050c09e8ed282a7372409c8db8812313743a0908125a64b643a592a7022202ac33085b507da01c626081f2804301c404880210d7602040a981d90102002c9d3800f05be0c2c576818d04ca066a0a9c4cd004202440408427092613a427a87c30e82420417a8091004201c404086bb02a607661318203087e43e20a9c16b0102002c16f830b274e054c18a8a2b031a066e0ec82b308ea215a0a9cf7d25c218641dc4091804201c40a9819b02d6180c18a86f705be1aec2778081077a08cc4db898905b214e403193bf0f861d049b9815513d202ac0888249054e3a2404842338c06015c277853900c64efc3e18741210208cc17ad2d925a61d2c953829d81560444330826f8b6a0e4a119c975009e261a0cdc07102a60c5401086f700ae05ac16f86bb09de02041de819b0e4e1cf403184e90926092411982a7053a48541378b82854f3b5402e8b0e853b2acc137c4171fa908ce13d830b0d7613349df87c321023de487c88bd072209bc512819504660bcc15385ab10ae038c9ec426f84f60b6c9c686c90cc216d44b1885f27b1024635280910fed09264a28c9902c6070637591f8833705ac37b84ef0382018c274849303362a0490a8b508337124c0b5808100ae1aec26693bf0f861d0484090f90722092496c92a7015623f20a9c0211efa184c970807100ae0b7c18586bb062e09bc14e81532576066a14ec2df04f60fa40cac19528a10926520828f12a907ce26e849b08b5054e2b9830b049101c6010807109de))))) (q (q (q (ReplayFast.packedGroup 6 0x28720a9c5a9193d04863378154823f2a340598c52823b12a422c40fb89a602cc07d41098d7a1afc03d410780de0d92082c3f508e103ae19a9293269d03a6160815301d2061c1c0900881d30e34a4440ad80162f82051d32f00f5020600581a280af002c43b40318016028a007c5bd0b762d5a006c00b034627ca005c00d001e070c0ec800b0d8203a427580ad00ae02040758031167e48544708865024103ae04080e9015a002c02b872109d613340828417263613dc40e8b390f861f1c2da874121021e5c96992d90e960444055866111aa0ca419a8107093a162a040c0ad001602040bf4057815a03a4275817f00161b040e189d7023e02044d385bd023a015c0d940ad81d213ac0bf800b099a1b04082800f038625e453780ad082e109c08f849301d6298a074c17f001604140e189db14e6303498d8b430103109c24981088017003c040817f01d213ac0db8c0b13b20f4c3c58b41001606e20dbc17f05ca070c0ed811e81d305fc04084cf001e070c4ed8c0d181e127c20b811f064a2d0c0db8bd881030414538849f020a07c4172897914de105c0e18a7309d6003c27c87c120fe298c0408a2904be093c0d6816304a208d407441f1820a2992075c0eb0e5a17d429886d5145106e6078829f108221740758bd68213003c213825b05c21dfc97440eb83d20b8408481b9126a1f2407540e989d6003c97a8105001e08641a880e883b7003c078869a8103003c04081b78d72179c075c30103d20b8445682d7018e030414080eb036e00920bfd3c9020b070c08f800f26ee05ac08281db09d600340e1811f001e2f8c5e7817f166a331c0f88be4820b00340e1810483b7003413c41d9a6ee047a0e3d24526860d0c01389008387003c630808083630ef445e87430545066e9e28b5682f70f9c8f741798cf630720b0c1c31839055626f845708a2114a0a9c48d059d018e26e80628297137c3ce412982f60352090cbed198e2fba08ec9d913ae1f944e74119a2c23f82056c0ad12f104562d1807d2255044e8e680d8820f299c4e79223166d03fe26e845708b210b41a1888081fb3ce481f84632045018e216806281e703445d540e984222afc90a8a3281bb08dc4f740db85b208b49b940d3885a182a064c1e9125e173417140c3a0823cec231902481370dd4813409388f23f52041c4bb0ef901de0cd815280e33cd4233901a801b02040069377001d003600780f10102036c00790d3001e4bdc06d800f018601c4006816b08be01dc62f831b09de048461d84e5020e12ac08a4077a64a09d2006c0db001e13bc049800f25ee003413d80db00e2030c007830709de05cc16f825b092601dc5be91e905121cf414a84491af101de183827b10ea1ef4064852b02460d0c07486a50bd6000c9ec90f8801b030c22f921926b2003434b80db00e2003c11484ef02e60b7c12d80cb131a04d403b849301063a2425540839d8603cc04d4071801e03c400780db01a6030c22f84ef01fa0ba407f84e10b96048406e86bb1efa4b8496180830232185430d9363023a1a642ac866900e1037600792f70186117c00780d301fa03fc34b94450242172c174830701ba044c08e81e921ca0634126821f0aee0a6a089c00f01fa030c22f80d301fe003409084e102260ce408ac02710a219c447b4113801e036c06980fd01fe030c22f84ef0956041e1b38335020e43e415c85f2820f31b438e8d4c81ff4c7c18d4093812605ca06cc58f0b2a01ea069c0d3001e4bdc061845f09de003c07e816b05d20c1c9d7885301ba1de45588875049a036412940fda792003c18380db05be0c5a06dc0db0101020e168827b0105036e00784ef01b6318438740db801e4bdc0b180da81c31aec35c870681b7003c97b80db001e097c16f80c308be0c1c27780fd01ba31840ca83070e0e1a5c35c866f05ae0a5c888811b22021ac409a80e103622a4c9be40fd84be0b7c13d90e9035a1cc412881ef249a1d12070c1b10b1e078206dc2df001e0c1c277884d01b64b0c3838315048a2c6c53f825481b7003c42682df09de036c13d82450e0e48fc123831528b24d2206dc0c308be003c42682df131a04d403b8315109a0c1c277824d05a2091406d40dd85a20c72061c0e101860372070c32101bb208c10c87bc81b7318438340d9a0e6071a069c0f1001d024e16f809281373b0c74090631f7a026c02f856701b903260f79250812324ec6e240638d764752030c60d0801008616f802080af02ac744404f813a0092011cc2526950086135943a801f008402b800f00c22e32007c0230042015c5c9800f172e13ac4dd8417009e13bc5c48ac500c62e54383947716460b8407040638042015c4dd80231726105c98a87c30e821f0483f849f001e2e5c27584e300c6294426792151646109c2f38f23056a4c8c0ab406382d6013a007c02100ae26ec0118b93009e003c5ca84cd082e4c543e18741210205ac52892a70e960b740aa829d25b1015e0108023009e015c08f805705be0c8424f809102d6109c0318977126226f43e1827b1ef2230c4e44063893e018c3e182df09de230c383810701922b1c13d8f7915a1032621380db14bd0246048832105be2694108816b12ee180c49882d9137a1f0c13d87411ef2055416389c881230c8416f816b00c61f043e1907f0e821da404884cf24462ccc5928b2b04f6) (ReplayFast.packedGroup 6 0x2c11981b901c203fc62480b91896135416e815701560e4487940ff801608cc05c8c4b0dea07ba05cc00b0dbe07943308bdb017203fc0bf8b1b024206ac365815506220a4a0aac00b024211f41194121801627b40dc80e102422d540588bdb02fe0bac58d80ff188e02e40f286610dbe31040aa808701a2103c214842b0d26310c33d8e748243002c5ed817f163616d401380ff188e02e44f681b903ea230c09085d10bc6310496b84c1085210b421581a500f62e9430e92f701e2424c409840282ff002c0bf80ff0dbe1c220bfc00b01fe311c05c8bdb04661ef462492e503b103fe0bf800b0466009c5ed88c9189202e40f2866109ae27b40dc80e101fe31049b486630e922d54a07907f174a510c6218429210e0ae415a94410236039414b8311015103fe0bf800b0466009c5ed88c9189202e40f2866109ae06e407081a301564b643a4907f0f5e07cc7bd84c726f610f4621842309da19ec24c8f2308da42cc09380fe83e70f7ca0541a39d1e05fe005823317b6232462489ed037203842da92d10a522d542ef8c408173002c5ed823303e602e44648c488173002c0d18b550466128c62181b917b6079433084d713da038433192d1263a009c62085b50e9241fc79190b302fe0edc10084c70782080c1f884470171080e7528a6c840310d44ae40b991aa48c41a180b88347002c11984a318862f6c01381a3001608cc0dc80e103e63d2c62482dd13da203c3a092c908d631020f9c00b046606e40708c47040231240ec81f31166203a0f9c00b03e62d5411984a31886009c5ed81a39e46068c8594201801608cc4a08bda83e7002c0dc8233188e2f6c4f680e12636250462441e58016079462486b90466135c0f98429098e2f6c21484a30cde0bac58d886307ba05520fdc13325ce0fd47c141f38016079462481ef0016310c24c8bdb0016079462482eb0cde08cc37f8c4703e6310c33d89ed0dbe418434b903d076e08042078411188107ce00582330a06002c0f28c4903df1ef45ed41e5801627b40dc80e11ee64f1c608811116aa2f6c3958af083b306e400589ed1882305c070400b82de002a0e1cbd523bd03be1de861f1ec246bc1ff80ef25e506e60b6816b0465069e2148f8e8347424c0bf4193851e48b414691f882432d545ed82ef0241061625d850481c30384542417f982205bc11b4173a91e0d1a0a8c1a7287103860b781d8804305cc11680e10042054416f817f04a609ec352891f000607f41db8025032606e20bfc25102fe061440782df0386068c7bc827b04a5068e0d180e082a30b7c07081c3022205440bf81e515d209440c2880f0e824b4c0d1c3bf034507960a8817f02220b7c07082fd03861c040d192d31ee6048c08d87490cc241fc129827b052a0a240c2825103de247c0124185a8860a7a0a8c0e1004300840dc40e181c220340e180e1045a068c0a88111030a21340f9866318c2091a0c2c29d030a098c129418584a20b740f981e70f5616f4402876b03f6061412982df0d4905460d1822d0386038414e826b1ee616f433081f30406094a070c1c304a608b40bf82a3053a09ec16f80e11f82203c3b481511ef2068a0a8c2df04f61ae458d87bd0cde1cf414a81e5041607cc16c828a81c30edc16f827b04a2054448f832701c21c1c0fe820100490b3637f87f8859719bc9e942a389da0a7a053c0a705ad0a7e0068210853b0204126425d84ba436204dc29d053e026c1518df2858f144c2ce42c59c8a3d92160c2611f2505f60be82b885770ae4458419b8ac6476205ac0b5033602c454342b990c6013484342b589ae43ea159c3eb001a065464e42a98bfe0aa2156c58d0885087610e8141029236ea10ecf19027a373a0cac50326f102d605980b503b5015e26f818e801b020411680310642003402b819504a5038e0c6821f25ba038c11f419585be0bf442692e7026609ec7aa8bc701da4f3c3448691083a065403d4057848e00340b581c305be0bf40f993030ea2202412992f525ce04cc7aa8bc704a203b420e8437049a15fc380906f00ad056e173822102b60872153cf3f1c3204dc78542a3853e0dcc704429f853a026c1c483711be9026e1c6838b01350a7616693f5071e0de480e429785864f9211ec4db031d007e14b82cb047a007a14dc5e90ce2153422c429785960a5c1c083691be90a5e6f583751ff1088e17785d11231061e628816f030d054e26d84a3085216b411187e30dde054a126c24d13e909de26d88ee84bf136c475424d82de09320c5c52b04ee00920bcc18b02f231720edca4302de076a0a8c08104be06e203bc16300ed0406080907902a1097e12f816f01020942149c3bd0be601f41ff428f89b220d4980428d87ce473c2f9428789b24912140c7ed05760062048c0910292051c6d64279948a16f4550426f9496132454f400385a6000c149426b8062015c39481c284d316ec3944265858a50f212ac38104a90806175827b0cde258a0d7c20102de2f8a005c00b035d096e00588c484ab002c210425380162792128c00b1389093e005841a849b002c50c4249801627ca123c00b14110916005841e846f002c611423380163112116c00b13a908060058c0483e7002c4d941f180162b720edc00b149107660058a948387002c4c241b9801626720dbc00b0831068e0058a1a830f002c640417f8016)) (q (ReplayFast.packedGroup 6 0x15142c982e58e0e1c3c1728a34862b0f3c0fb8b5685db0bb47e2422b8456401a189c03b0665096e12d8ffd1bce0a2c7fa425b8626002c12d901a862737c41298dfc85f707dc6cd42ed9bb6096c7e642d78dea3d5a14ec5950b260b5c14e82e9830e0afc126429d8a86151c2c982d7050e0a72171c1b9053e38742818e0a85c33fbc2818fe085af165415185470a8600840b781830546008414389ee83e719bc0f942cf9b6e098c6d842c586a63152161c663174d0af6705826b20510a86150825104d637ba150cdfb053e3fea148c2c72231029e05384c684f30a7c149900a84df09bc0ed85bf04f105ce1ca844702e60d9213ed039203e4e5c79b425d9cf241541e69036847337f411c8e0a84af416c1239040849f093c8089041053e3842127c24f200e0a4c6f7424f8372002c703424b8c7216820ccc2e703310906147822d1fbd08ae703825b2049068637a84d925f2095c13e83e881fb09ec21981ad0342258c04591a32109028e14880a280e303f4038846508c23cc2106d44f1e3507c66d082371b4506de7368d9f049239ba0d5ce6504ee39ba0d2c7ef058609720cdc19b034a3adc12f8eb2834b08dc13b8eae83373ad475882631d79061672e8e6f059239b20b3c10b239e49ba085c5f324da0ff2081c65b0d2502e614781aa80cf47e417d92e4806b169402f856304561f9a000c0351b9600040a48f62806b02e401a83a51eca0004723403182da00c201ac0b900023d8c01a839f089d00d67af800101720ea401a80011ec615842b48f691e92073c3578f6b08963dba01acf5f02163d7406a8e39079600d405c810300cd042e00080b907523d7c7b1803d02163c447ac81cf0fe63d22085cf5f00ce1e4c3b280010216480423988a50009042e00080b90752073c74d8f4880cf019c16780b980023d8c05c8f5f04be035207fc569034902e606a80011ec631bc0dc82371eba4af47b24067800212647b14065830a121202ac159038500060f881b71eba066c0008f5f073a372c01780b91eca14cc02a80650fad015602a80011ebe02e47b281b71eba14cc06a819b07f239147b4855b05d101560db8f5d033600047af839d1b9600bc05c8f650a660354748824100a9019686392aa800306dc7ae80d501720d2400f824f000a000403284731c71019600080b91eca0f2c03284391c8a03fa032c0b91eca46143c0913b0aba066c7a4806705a5000603480b91eca15740cd808b00420a8412587d7218e461471c809d004a0b4c8c28e3918de000403282bd226a3c447b383c702164ccc8cc82ed041a059c16b424b81723d942ae853303360ba416282d300ca019c7888f490496459471b42a18aba14cc3c68791218e1f64174840f05c5093e252819a836f066c1d18dcb02860c520cdc0b91eca066c6e5824701a90036251800c833702e47b280d5052e098c7ae8f5f088a3c5c7b5869f1ed902e61898f5f0172372c1d3819b01aa09447ae8043094648a4002419b8172372c1d3800d095502e606a8f6f0a060c4c7af826b036e163c0cd83a11eba00bc02d829d004203dc2078e9101720b4c081c78d218e0b8205ccf6f18de15942b085691eda3da47a486eb0496040c3878621054216bc05c4245a292093a0dbc1b703e3140c7b741b7806207c20cdc3131ebe09ac1d08f5d0c46165c0cd8e91048a3dfc3c7879b036e0f247b3863f1edd09162b085691ed210e47a4419b8c4609ac02d80f7033609147b387a70c6644ec7b4856105a50c4e06a8e3f1e220e6c18b806f1c7e3c441cd8312862f372c14f81371eba0c562238ed68627486c46b430f9c2a4114135902c81030204186c16f004102060b78080860315d42c842ff915608c216dc2dd05b6076a17ec183045a40da17dc5471c810bd680981b920b10bc6094811904be2272174c3670b11093e1b3824e848b0d9c12242e386ce0caa170c36706590b7e1b3832e85a70d9c1a742cf86ce0d2a0dbc367036d002e1c2800a85970e1c00542c98706002a15fc40900150a96250800a85471054005429f8702002a14bc37f00150a4e1c5800a851f1254005428d86f6002a145c379001509de1bb800a84d70dd4005426386e6002a12fc3710015096e1b7800a84ab0db4005425386d6002a128c369001509261c7800a848f0e3400542378712002a119c585001508b62c3800a838f13740e340ff86e603fa0c5c3030315047e08f89f6833700bc12a414589be051202fc05f0335082e464803080070b24001420384be00c20f9c277006107be13382a483cb042445141d982121562092c547057d005600a812482bb176c0ae882283730df400541ab8432176c8b9882282af02040104085810a002a048c1570121041627f8104834b019c94641458cca4d02090c121029251ca09dd479034a04ec0a28dc2834b3bf4766813f1b6503a607483b30015068e09182ca8307101c005417f822a148c2d141578272050409e8db4802f005c00541559c8221c42cc41219bfa05046e140ff836e096c3d48001256903862eb818302124aca04dc3b10136002a00fc3ad003e002a018c031004309240b5802081730c3c18982d6801704840dc80e1001603fc62482dd0172312c119815525921d44404888b16fe311a0aac00b13d904860058c41001608cc26c80ff189202e462581b901c204843a88809254e16d41c892448243) (q (ReplayFast.packedGroup 6 0x89e8208e1104d640aa0fbc34b08522242070c0e1248d06961a5832e833701c43264173a0160b8c81c41678ad60b4a0afcf2f04a23cea0aac07f02be091c153413b996e05ca038c13b0336150c1c283710276066c2a183850c7e060c05d821902aa058c038413b830607dc09d86cd044e069403783fb06ca284c3218166834b089c84b813b0d9a152c0fb832d0306009c074878723c610ec8868f8f1ea20fcc321816b1b4e06940ee8219051e3ebc4c7422782761b342a581f7065a060c013822701d21e1c8f1843b221a069c0de8f5107e60cdc32185f11b4e06940fd82a11329089e1968183044d04ee0fb81830276143c2a680e900de0dbc1b242bb9cbe0a5c73c416b93a617c209dc13b0576425a09dc183065a07dc09d86350c8605ac037801b012905ae0748dbd1c36168c0b18090827707dc0c1816b01d236f489f82bb037e00248e783ff0176058c09d416b81760cb4013816b05620ccc23d82c886670ac40c1848100de4bcc3f8804124360cb4013833308f64b9c0b493ef179d0b262f48f9513a505ae0fb818309f605ac152903f0d3e40da0fbc56f0c7e0b4a0cdc18304a60fec174402d8306066c427802d05d2097402183470aa245c41c482630715066e0fb819b05920e3432281d70b410e360c18fd48593066c0fb818304a6010c1a38551030645c20cdc1f70042060c164825300860e2407a922903350e2673382631cf10b2605d81f7030648ec32282c883ef060c125809b0f0e07dc05d83370c8a0e220fbc021030602146fe402d8a8e48ec3c38159030608e41c6901b1cda035481d903903ee14ec2b0838f0442475c0168fb6871f02140b8438d857a09ac1e68e6687170f34814438985e208845ab43858c7e42b21c1c34b044d0b369c4832e84a7094c16642c9870a0e0a12dd2290be5092e12d824b04b60b246f482511be50b2612d826b053e3fda143c221050d09de8bb86290c4e4152065c0cb01a202849bd425384a608dc13b425384a6097c0dc8ff884a7094c7ff40f384b203ca129c253203909de166827705923fd21c3c2d30456169a17ac429070105ae0b582f5046e0a5c80641a78696069a04fc0d1013e41ea1c2c38504be06e47e143859f9a094c7e243839f9e3f541288fc6859b0b347fe8ff704c64022166c2cd2036095481b42cd84a20a5c8134157859a055a16bc2d702ad05ce0b9815685c30b840ab40ad815a055a171c2e302ad0196032815680cf019c0ab4381a3ce055a106c20d02ad06860d08156820b04140ab41938326055a0dac1b502ad0dfe78d815682fb05f40ab4195832a055a15cc2b902ad0aee15d8156856b0ad40ab415382a6055a08ec11d02ad067e0cf8156835306a40ab437d9196055a1bdc55502ad0de623e815686ef469c0ab4375993a055a1b9c5ef02ad0dc664d815686df218c0ab436d917e055a1b5d08702ad0da6972815686cf44940ab43639e96055a1a8c4a902ad0d3e25381568697135c0ab43458dfe055a19fc6f902ad0ce637a8156866f1c140ab43338e06055a197c50502ad0cb62808156865713fc0ab432789b6055a192c4d902ad0c7e1499054863b055c6ef8fd905260b82122c56104890c6e0ab9229007a13ec879431782ae13642f08336862b0d541d44313a85e0524a2f41838a06055a05dc0bb0306008201dc03b0f050c36879815685d3055c281809a85cb23fc0ab42d38b42004c2cc42a183ba3a5c04d40e1877a038214ed095001246aa14cce1d20a209ac819413f81f2394409f8e32848b0914169418383060ba20b5d04520060b2481e416782d6059a143c119109e2d5a125c29304be06e46f2422b8b42004c856416f854208aa010c02102de27ba0a0c1411bf605240a1902b1df6111c15090248283050477d81391e6601ac89b91ef0082010c7358f891ff6150474f87590eb640941e58312828305048158095088e3fec125902f03ae3f4a125c297204905060a381411df651ac799423d844205c618689aa82db233c00985a082d705ac0dc82c91fad05ae7e282371f91059e7e38fdf052e3f520aec075003d056612580131c8102b626b84a9088e10d42228992806300c40b6816b015902ee15182bf030d015614c87fd1f09004e009829d1fba075c14e854700261654703824f045638fc4c1401382ae140c02a81570a8a150c14e85490a8e164c2ca801302b20a1c16b80bb209a1abc81c415983ea14b42ca85450a86151c2a4829d00aa055c14380d50a1e218c26b940b08b2114c0ac816707fe1bac89590970a1205747da90051bce159c016415d80161aa40ae4167853a151c2ca8817233e096c0eb848882bb44ac1ff85090dd638120accffd0f12213c8cf912b0a1216440904013850e03540b881f502ba3ff443184590f12213c022919f23ea0564009816682bb218c147815c82e31bf414380d510c60574042828f20723ff46fe831520d239b202ac31700aa0a742a385430b2a400428190390282051c0058f371e0251ac70040558b26015428185450a860b9202ac317053a15242a385430a8a164c2ca852d01aa0a1c11e870906363ff481e803b1f021d643ad886308b20c4c0b8884f12da01547d4919f02cd0c6e1478863043108f62a18547062e0a1c2a4829d01aa15143ca823d0e06034418d8ffd062a39b218dc0d106360c54357900286371abc73943178a86) (ReplayFast.packedGroup 6 0x192a030c05b005e3cbc79f824704c637249388f3280b70d441b4402f805e0144192806d06520a7c09b8dc90ade05cc07082d2805f014419283c700da0ca468380ad1b9200bc030839b1e66016c7a1856b248e0ef487c8543243e01ec0ec86551e8e3d142b2853d1efe46e416f405b80b601441e3806d0ac209147bf80f90f1a3ca471a90c7286e0d3479040ad80a201b41d38368813301a40ae406d86e6050a030cf3d06e606e2028c1a506e601446e48247053e09ac79f8f2f1e660dd414e405186e6014409d8f2f028649cc79440519e6604dc131923b1e7d00b62a684c707c2429a015c043189d008e181802301310056350821910461ef400a401f8056094a000c0010102176a000c34900c2000404a834b005a487c00f81cf0c660ab4200842b00d2020490d845b02c6194c3348050803f007c016807100c20d2c036832e805b0d2400f828f000200c44d8802d003e0d2c0008031136202b4030809500da49cc009858d0c9612fc084842b0c96000400f89b100c2131c1fb80bd03020082036c3490055018601883490002007c021922900c20d1c1638551011e01ac036912b069625b40568447069602044c98051855e2f3a00fc001069200762f980692452010c0b7400186920f5c0008349003a092a000c001003e151c028834b069207bc05686a1104608441b188da815b0d24147832f00ef01c40164001803e04941a480010c8a18ec03b84008003007c2a38051030646d400f854700a2060c1a48787000218cc2008163024a141a000c0010479007e1a4809b003e000c21a80ad03be05f40f141df815a0d2404d801f086a000c0ef8d6303c743e43c381e283bf02b41a4809b003e10d41468cab03be43e43c341df8136078c00140ad8692026c00f844505221ab40568349013604a60c19048815b0d2404d800304c2007c2228291086a05f4131826b21f21e1c0ef80ad22ca1a8c70b40ff81fe4452000c00b025209ac17d8000863b1534307431b86a20db2125c3ab04950c3e1a58003065d0bc62b782d285db284c0f2851085c7098c82d42cf827a3cb2164c78703b90af6006838285770a94707418f864e0d9c0c78274833f15ac16988010a8e067a15ad29125361a4a153c33f06e50a86368897c85330c9491691af0c6a0da2145c2f1047906ae15081ab04be08dc73441ef83de0a64732828b1b3d0a66149825f1b3907be7368e6704d636820c2c185057608dc0dc8e608337099c0cd81ee85230c3c148828d04c6380a148cdf9048e4082085d15b021509f60e5887a83e303d407b81f084f3072404f80cc84ab40d4829826b1c450746337811106d5072e2158653036905f60be826b048e35520beccaf04c632a20bac107142605ce03791cf063647e202fc0690be500ae02f802a82df47bc186415f8306381a0a1cf3b052e3cfa015c183005504de0af8f32803702540378509212e006a056c09b088e02b40a180ad0afa04e46e382631b8102b616780ad1df209ac77f40ad859e0b241238ef680cf09d43f0827280bf060c0338251052e40ba015c37b00be4122001c081000500760c1816e8007060c0018351012a003400e909702dd00761a880ad0b42000c04a800d026e2b5457083030056440c148801d05d900ae0018351012a04dc56a8ae1015a1684006830322060a4400e802a826f0d44056800d1c7e205c2b791970b3e2b542a48f1d02d102b60018351012a003400f8ad515c20c0c03cc27b212e01e49a5400381022b540568447086a000c87c40b9826e0a9c05c826b1c3104de8249025051a381a05cc263054d02b60568ad480cf0dec7fd82632029017e12a9024805700ac128829f1bb100ae6eb826b1f85002e033802b04d60a2c81c800b00bd019e005802b203e0a4c15e805f83060a6201bc049235608041f1402b801637dc700825f026e0af2005c02b0016060c70e802b00160a7c0c1905080170ca4171817300163802015c02b0172017c01b8325077a491c08c817521f6205c03341199142491a01bc02b006e017e6bd8d410a8e157a01bc0b9006e400413c8183203100de05c802b006e0ad414e834b2086131c149843520a900de3c380b900560fd41f98119212e0a74821829320aa11142238fa51d8a41947df90671e0e017c3e7803682330f0c1f983f5097a02e4015835f001a04640bac31f2085046619787870a8e46ac28b804902fa0ae43299445215619141108da702e204641498128817300ac6f68e130a8e02e41a3834b0012425400691d1065e191418e40b999620c941de90f9086a3dec05c8e0a805700ac09b8e0b046e380209bc1831c3900ae123817503a2003484b81cb0f0e111c1a58445086a3c0409b824704920d246b28fb901aa413413e8f51006e15d475c875320961d7401541d1848e092481c41cb9aca22820bac247200104ee03780430275041627d806f23de3ba466f8eed1dca38b428481b907960c34775802101ea04147454033869200cc7748cdf1dda097c1998eeb114248ea019c349012a075c0e581d11dc23bfc771825f06e215a47828445008644dc78492291da214fc74d875f0eaa3e040ba803303ea38bc2f9906886e30dc413182971de10dc677c82511de50cce77282511dcd0b3e1678db285930a341318db2854f40bc1238dfa85430e247364227844e0a846fd825f1c0d0a86149828b2049)))) (q (q (ReplayFast.packedGroup 6 0xaf42ed828f00160104051801b00ed028e1dd91f880830af42ed828f0306002c03492292436010c020926300e208ca00bc0b50306002c00b8da702c6066c2ed828f1bb9005e01880b503060cb4013800b002e024c14785db0852131c05080a301ca068a051c04907c6033200bc0270062005c024890122b5005e0188183065a009c00b824b02ee05cc31f8639102e491c7a883f501a210bc05140b5801600240b180bd10da1fd203fc6950619002e0058879001600c40b78325032618dc32191f902c60052005c07f006205bc068800b068a02d43de80b9010a369205cc081139902d601880b4801700c4040816f0276002c018816f01a201fc05c834b001a10a41ba81bd117608bc32283f5036e030c01082a50472091c12e40c3810a07c46cc400b806205bc068807f017202042ed828f016a041c042813d001601c494880c2820f36840c18da4816b02040b7813a80ff02e4018808102de00d40eb869509f60c3415e810700fe05540c1813b030901fe05c869509f60c3401883450f7a01fc040816f139a02d473b407f868a1ef40bd803503ae191c2da80b90d2a13ec1868031026e02040b789cd057e01fa0bdc0b900de0af48e740b982f6060c05c82bd035502e605c817b030618ec15981ab800205020bdc17b0136191431d82cc82f700c4040816f006a075c0bd81ab053204ea00bc0e90306005a05cc2e9017108ce1f88286845f0d2ca1c40eb869603aa113c36106fd07de01a83188297052c1b4419f806a067a0cdc1f70335069e00681a6843717d413b4055831a015210bc34f0aad07ee00681fa841700d4885420381ae142a064c0c9006907e61d4825283e70d3c18a40df806a037a069c35101a506f61a581bc83df0d2c94441e3869e0d6a0efd3fd0069076601a859a837300d457c41a5806a09d20d1c00d05e9066e0068f8283130ce46424181806a16820bec03504e505de2c9803482e7163401a416f84ce00d20b5c5df006a099c8ba415d806a48ca0abc34b08a5038e17380e281d70d44075415582aa00d428d850f0b1a15d40cd816b0c8d055601a8075102e0fe41b286470c9a099c94841518c7207e20a1c035059203a209ec021006a099c0b885c513ed04ee05a82a1004104de1308034805f19ec01741258bce4d3a06bc5970069021e1a580f1060e00d4308940f04c2055c99c85a302a100ce3948c52805b00843378b1b005a021c0198303182500ce42e8b1b0d7200cc58d866f10d2085c9e981eb0346081c08d802510ae0044457408784f6304a016c0d7068a01c40438c550042034405a802c81af080c5ee4087864e0ce464282d7045e0df406b402d810e1b7c1a8802d0bb619ec24c8e7f058e1484349402d864e1ae4214802d06dd046624c8fe481ff060c6fe40fb9c1e40fc12580f9067a042c73f40d78b6a01fe5438ba716ae00840f380b505b207fc3b6874f01b64b642568c5300fe061c5ee81f3089a315203fc20b17b900de229811d085a30a201ac003006a0c3c19b803725ea2b8201bc157061e0cdc01a9377281e176c01a8377132a2ae45798afb05022bf201ac0811592265400180ff024a00d457e80d700fe04ec01b936902321d2499085da81af4e8c01a81250006265409d82dd006e4da407d8ac90e92035c83f9443026e176a09dc00302ae2bea01bc035024a000c1a98af2806b000c4ca8027006e021404a8623054a37746fe832d04da190c322863d057e07d400582e91c12383475f855b046614bc2d28dd30fb61f740bb80350fbe1e646d485fb0cee03b47a892f3057504e61628c68826f0a149ed4125806228b2046c34b0852023208cc3730d0a155a084d0f9085a0d0c1dd83e4820b04cc57040ff854e0cfc01bc095000600da070c34f16e9030e2c88008809f012402740a785aa0b441a58429014e06ea056c08b0112009203dc429001a0214152822d057a0e1c704406d86a20bd419d834b0f6606f4302406186a2489a028c35905c900ce751821a805f126481f401586e6002600a8009006649cc017921b00de3f747e582511fa500be0048033002a00bc2bd805102723bec1288ef480a349cc2c08139020900ce0048015003e01bc90d857b002a00bc004801f00de486c09c8ef5052e3c2a00ac015001213ec017857b02723bec1318032802b0024021808f09f6014415e91ab088e050400a828f05c6030a028c009008613ec12d4009806e009c0308581017201b40288e07052e37bc03d832b06ea10d41b284c700120fcc89f8647017501ee703829700f637ba028c58100a101ee01388a080db01842c0803700da0146165824700a2401a036c581017215e47038e23052e37bc222869f1c410186017806d1c3201842b8856f0ada37546fd825508ce03fa030c06d1c3200dc01382d30c4601ec6fd8375102e425c6d58dd500c20fcc70f8035001619046f140618006004c1a581f900c2131a03dc375000101b609e802e80c310ac25f4051888e055201bc227049e00dc028806120920a4c70c4061849208dc7034051844e093c01b82571c2100de1ba8369053900be79d8051005e3cbc683805b006e3ccc12f88a11e7900de030805b005e3cbc683856f257a37241498f3d0f6e00dc3198118806f01842b7802f1e5e151c02d8d07257a37241498f3d1e1e1edc7a1806d0c82074c00580371e42062471a406da796) (q (ReplayFast.packedGroup 6 0xba003c0010102002c010824d006225f4003880f0e82420406e888b139a27dc33789dd262e2652003c001000e0d240318211010201441269415137e03c411a8400800f00040318211010201441268007101e1ec4a0a89bf25ee049c24c8ca0800f00040058021010200c44be84d3029a008c0288063042213b402e8183065a20a435b824d0f3e420444589cd13ee1ae426383b5078a12643ba8425163619bc2da8157037e0ca419e811b07b20c4401280b7015e014c1ac8007247a3ac2011c023069201a4211800100a2018c10884ed0102093497b89bf282a19ec24c87b480d3000401184c300a2018c04086df00160084126810d02c6204c018897d00d21d0484080dd111627344fb8b1b21260452034c06302c6014410885a30bea203c3dc402389821f5402e8183085a008c3458770804710ac0348001074a018c108805d03060cb404080510dbe002c0108709093200c44ee88272666213c3668023006d01a602e8183049610b419e877080c710a40318001001601740c1832d049a245c2438485017601c445d822b07e60a948bb4063810204cc4ee405d86ea020402e803112f901760408211139a00040a7805109da02040058021049a1ef44fb85bb05ba06cc9b280ab027626fc08b899480a302044fc805106fa26fc000833900160084126818912fa10dc42189aa80a300044fb824d00160084018897d1116201c3a785bb036609a406e9395139a02ac088805102fa0f444ee40518002002c0ad818d032e2b82026c00104e20b8200dc6ed003600d635c83270852131c00683c50f66245c01a81cb037601340a240358f660d5485282b280370ce40a94017861606a200ac00106d20ef4744831726860cd409280eb0d9a051422c81c502fd002e00a81830002002c0408017002a1c2400cc3350295002e00080150032020400b870906420844192891106f209c4005401983060056000801706d20d4400a802706f2058c87c81150401005e29c8001002e0c1435d801b00c600640b688bd21f200d4028806f00ea03a41a082fe80a3473c97993a8806b0c942f9809b0612007c034804e8033006401a808900a100d600b8081034227dc0318e89075e02fc4be401b802e020400c8001060a0d440b683bd03421aec02e88a121f23b5492f937b003e03bc965909702ea078200cc0811329005e04089dc80170004126828f04823f9c169856f02b246ba000c00b003608641a2833700020a9c01a8077002e00644fb8c692886203c3a08031151a2f9403c8c5324ca04443958c1a80f300640058337068a2f9400080170306035c01a85df03be030419a80d3008302b40744019802e00642ef9335002e05bc0008019040617d41e380770452002c00d8183068a0cdc15380350082063403c83d10cae05840bc880f0dc604e203cc0410032002c00d83370002005c2ef81df018205bc01a92dd031a05ac1018a7525b6202c926818a8083002c19b8a650032002c0c183530001006600b816f00ee002c19b803100f20bdc02089cd17ba00645324041801600c400b816f0306000406b8035031a020c47c80410142027c31a83fe810700c40058337002e006c10c807700f2510c407816f006a063432b8a8709a20b9c840822104ca16d436186610529010600581830002035c02040798062005c0b7800b03060cdc00080d7054e00d44fc8a8f18aa14a45f385b5031a09e40ef40418392033200cc00b00360864276800101ae0b7496485290e9216d483f905f0c91005e03b800b003608640c18345066e0004153801716c22d7ca21880f0e8200c40ed92d906a604ea00bc031003201dc005833703060d1400080d7002e0104546918d150e3a2405181c92301010600c80770016060c1a2833700020a9c03c804118d101e600c80b100ee079c005801b04320d1419b80012886203c3a08769263a4b240ff889918a5006603b800b003608640c18345066e000415389f913ee0bdc00c803100420d4c4be407780160cdc0c18345000201dc4df89f7139a00c4183897d01920d4c0b88663004101de005801b04320d1419b8001054e00d403b807917622c9c5d7816f006229545c5818d07a2195c0b0864e80f301dc005801b0432060c1a283370002126403c8b5f0062076c1a9808680f304dc00d800b03060cdc00082a700f21a5c0bc8fe480f318bc01a40778002035c01a8077026e184416093770002035c005818303ea033c00d8219066e0a9c03c8499165a315203cc00b0036086433d8183068a000415382b5023101de0058183068a0cdc0008baf006229541a982c28083463409c401b8036000406b800b03060ada00dc00b000200d40458216802f002c1a283371d4e0b6c546400b86e60006040800b006a009c00b834b13ba0c0c02f89cd076e01e413d880b00020cbc00d84c10082092c174863f00ee029402790fd051501de00b89dd0002009c02f89cd060601e41064001802e2774013805f139a0c0c03c800103060502020c1ef011d006e1a5832f004e017c03b804102a2006a020c00b0d2a13ec0378509112e010203bc34b11760cbc181801700ee46c48f7808f0106010c44b80708107002c01a828b010607543c3801e80ef2114174405f869610a40fd84c68083473c03886488037425c00580e90212050a00bc085006202d400b801b136247bc34a805e8037) (ReplayFast.packedGroup 6 0x9f434b8103067a10f4181810b078a14ac0b482a901de3f52019c0090052176c24c800d029e0d44172824b18aa51a419e8089021639b2004c0290bb6126400680e5010a004400680290bb612640868029001a176c24c8085013202540a789b1021a49cc0ea800900e202cc110803c8013043407280b3001200f2014c00d00520a940868029020e03dc1594029869e251c0238039069e00cc0b18131026604b4028812d008e00a401c834f001e02b435c83271fd611fc3a64047820a0d3c0234029869e00a40828047811a011a014c03300720d3c027816502c604c4099812d005201460078327001a053c19780b901262f3c06880e30d5e052460986cd0112380a014c58f002600e41a7800f0d720e7c0ea808b015a00a4177835d047e087c2e880510b06236413f4051847e197410484828053003c1a7836d0066053c0688bab0051013e1a78047073e3e0a023c34f001e0c4c19c803480730d3c019800f029e00e402781e301be075c0e98091008e015497b805080ab0d3c00b822300f5013e0278039122e4bdc07080e7086202b40be404f869e0ada023c0d1042a2c6c0e14039869e00cc0a78039008e0adc0b18165025a013c056808b015203cc028404f9eb2010c0f94047801e0d3c193816302ca04cc098832f007200cc02382ef00ae475c027809703ae030c1988066809f003c193834f065e00cc01c813302c6011c02b91d702ca013c0cf8066809f00cc1a78039001e04cc0b1804706da09640144047801a00f45a28c1305b20224069403d829e04ea01cc00f0066053c0688215042628d45ea86b9026605948df866f1c7900ce0628038802303fc703400f801e0114019400f8066003c008834f272a0d54066816301060192008c0110066003c00685db093200f40d8814f023e314c04483511faa0814736403d8bb61264008830b0066003c0fa800d029e0d440d8811f18a602247368fd512da2f54109820f01aa00ec7fe833d0676013c2588135119a0bfa019c00f00660032008c00f001a0044019c0e5054a0214086800101ee0374004934900410046007800d017a00f45ee8045002233146094011808a003405e803d001e4e541a88bdd03d600cc036894906aa0334091801080670b4401e800d017a0114007837306a22f742ed849900664d24a22819900b100ce18586bb0dd6011c01980551fc6415c103862b20b9015610d8629040e3f7a019c1ed05a202f402e86270066015408880ce80bb0b447f1820502ba075c73e80751c19015617081b302ba075c03a8e0a808f1bac16886bb1faa40ec102815d040e086c1e894030e3e0152022c02106e500f61d78039807a0032004c0f50ae203740c080091c0e24ac035927303aa0c0c15591ef04c9003e006814f007202f400783af007900e60068b5f0072011402d80fb008e126417c4047801a2d7c01c804500b6008407d835101463a9c0a7832121f231849a185db08462ebc01185b503ce4b0c2f9908901b6049c1a488e90ecd01160068b5f007200f61528099021900e603c814f01a2028c058807f001d008e0b1803880373184028400d829e006c1528085001a00f404f8023017639b44d88dfc8047003401e809f003602ec042814f02be26c4059400d80360a94042800d0046000e001802706f243e404c88a1040210b400f804707f20c04961807c8047006c1528085001a009c0a78369077a026400e80e9072244341a180210bfa2404063400d804e0af495d800d017637f200dc37306a2006c1d783350296008a00dc063008a008c19c80870036086401e80fb0cde0bac02e8111016a1d2483f944300de01a40dc80fd25ed01767d5806e808b00f4031866300ba053c0dc83d10089006e01e80fb069610a426380b70ea2202400d802100460404185906f0e960174031866105ce0dac15c811b0dd2029c0dd82890142089201ac6ed006902de05b80b500460744031408386aa020c087410d81ca08b4094903681bf037c08681d8818f0c940c985f323f2473c1f3830d117a0c72059c2a50176027673681831ced026608380f7235d011e18691af23f20f5434a9097013a026401280f1008e03040ee400f807a314c5ab8a87001e02ca03fcb5f004616fc0448e70808b01bc05e8a74803b007427d807e8073071c4808343061a031c0228323018200e2069ce6d0292051c06940fb8d761ae401040838dd6065203dc0e11286090c041400781f6001a000c007000201ea086c001031d042600082ec820f000417841018002069a033c00100cd03e6000873681ef00040b340f580020b4a077c13f000d02ee00080ba81d700040b640e58546001a042c085000d0376000822a81af000413740d38202001a067c0010535024e049800680530004014407d800201f2066c001044d032639980068187000498740c180024b2a05fc0011f1d02f660b80068173369c00340b7a6d2001a05ad265000d02ce968800681634c6c00340af80021f2a052c00123a1028e0588006813f02cc003408f81ea001a044c40f000d021e0008c668107000431040798002144203bc0f7000d01d607c800680df000460c406980022eb2031c001035d01760008b5c80a700045454051800209c201ec001030d008e0008c6480430004384400b807a042a003c00100c6084402e818300a2002c010824d0932001c05d82fd0456))) (q (ReplayFast.packedGroup 5 0xc2c075802b237a007c8e782b12691000e18580eb01760074001839101d1000600486bb0002017c0374009800e00c4029800d001e02ec04282a50022043404a81d70011003e0188045000e003401a85db0932176c35c8351150e014c54780890cf613b41b9903f00660c0c00782ef002a16d47a68a5501e2424c0f4917a802b28d48d1924d22ed003e068813b1cd90036006835100b60054010400d8062003404282a5000e014c54780010bb619ec516805301ca043400880dd03ae3fca006c021004e001c0188053151e000407285db09da28b45328a7505d62c6c337827b076e202c2da8963004a3d340fe8a548017073c91781ad22ca3faa004c38d1fb9001e0038009001e0d4400c40078052176c24c800d029e001c068803d005a022404e4007800e002401485db093200340a78017005e0e7c016808900160272016c00f029e00b2017c00f002e001c01485db093200340a7802f09f6002c024402f801a003c01485db093200241a8802f03f200e458d821b008602245ee4043905640ea01cc351028a0d5c2c1402f864e0cba00bc09f17ba003c003802f007e046c00b402f801e19bc0048351000e06d408e842d0086005e609830304f646c41ae4007800e0024030800906a200a42ed814f002e00e4a3480070012003c35c8327001a02ac24c809b01d20d240178075011e0e5c6d4862907f23832017c499019200bc4a586930cb23d4201cc00906a200a42ed800709320034023814f001e00a42ed84990012001c01c82ef013603a447c83570126067410a8a34808f027473c8da10c52026c02383f91cf900e601485db0932003c006814f0072034401e8049813a0224016c02d17b900e6004800700c1005e0078029001200e419c85db0932005c01e814f01a20d4474040398672016a003c009001e0c6c00340338d2e05e481f818320a5001e00480290bb612640078327000e00cc1a8824b1be6151c19790cd1ba6475c6ee4033801a00a42ed8499000e00440448009001e0e6c2b780a50066315433d8e0f028a1a4a003c0090052176c24c800f0d720c9c006800706920e6c2b780a5006600e407881631ea2108c090808918aa2e9c276867b0f6a3f0201cc00f001200a42ed8499001a024c06f81d3007207d41778259008e030451a91a300923ff401d80d48093022403b88e318a9011e064807700ea38a201cc14f01a200f471480771cd900ce0048015001d001e00380330be646bc078820a8067002401485db093200340a78af3013e0224019824b03ee39b4200804922b500ce1a88008800f00a42ed80330cf600242c780290bb6126400786b9029e0d4417280070496) (q (ReplayFast.packedGroup 4 0xc4004834b000e00041a88003001a01cc2ed8499001600449618005001e03a419d833d05fe14ac1e28283225e1a1c888400f80020d440088009001a01cc2ed84990006001c0058005012622ac00781cd0225003e0d2939502f90016961812f02560ce41a8830b000a500c1d2839f002600540ec827b002e04240ea808b03ae07940658232800b00140458a2c800b4b0c19c8019115601cc1a8834b0a563d641e287e307fe10ac375861f0462003c0c881f5000a00ec80486a7201d006619e8399268e14aa00bc687288900561a8834b006e30a4339842b070100460058009001a01cc2ed849900060ce400083510696001c0788163001e07d400880bf01f210b4188833d002a08c40f68cc5015e00dc22c804b043a00ec1678de8802b152c2a18459007e03a2008c0070012000c19c800d00e6176c24c800b000203c400780ed06a208ec00a833b00260044516401383f2092c0098545241a116200ac34b0b8e0bcc11883f7225e1eea008c0e706a21aec1a583f91ea21bc42e3842d01b20cec020400f81ae01e4026400b801200041a886bb00163184011400b800e0004006800900e606c42ed849900060d4418592c3001e28b4532808b04f6002c0e082aa801f006c049400d800e29d2001c373000300240008085054a00340018010801b) (ReplayFast.packedGroup 0 0x102)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38191 : (runProg 6 (evenMask 217) (s38191,get4 s38191 0) p38191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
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
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h60 h64 h72 h76 h79 h80 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s38191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R Z7743 u104 104),(R u1 Z3 1)⟩,⟨(R Z1121 u24 24),(R Z4864 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R Z5641 u26 26),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨Z2815,(R Z6858 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u12 Z146 12),Z4184,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u93 Z1292 93),(R Z5136 u27 27),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2235,Z5807,Z2235,Z2235⟩,⟨Z3016,(R Z7021 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4494 u27 27),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1590 93),(R Z5377 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2477 80),Z6272,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3305,(R Z7267 u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4759 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1831,Z5502,Z1831,Z1831⟩,⟨Z2628,Z6668,Z2628,Z2628⟩,⟨Z3632,Z7533,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3996 u72 72),(R Z7773 u104 104),(R u65 Z31 65)⟩,⟨Z1144,(R Z4900 u72 72),Z1144,Z1144⟩,⟨Z2056,(R Z5666 u27 27),Z2056,Z2056⟩,⟨Z2835,(R Z6882 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z227 65),(R Z4294 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1401,Z5163,Z1401,Z1401⟩,⟨(R u60 (R u12 Z2262 12) 60),Z5968,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 Z3055 60),Z7092,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4537 u32 32),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5417 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),Z6444,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3331,(R Z7319 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z934,(R (R Z4797 u20 20) u72 72),Z934,Z934⟩,⟨Z1858,(R Z5530 u27 27),Z1858,Z1858⟩,⟨(R Z2679 u124 124),Z6724,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3674,Z7550,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4032 u72 72),(R (R Z7802 u64 64) u104 104),(R u65 Z64 65)⟩,⟨Z1181,(R Z5090 u27 27),Z1181,Z1181⟩,⟨(R u106 Z2174 106),(R Z5708 u32 32),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2879,Z6952,Z2879,Z2879⟩⟩,⟨⟨Z283,Z4362,Z283,Z283⟩,⟨(R u29 Z1483 29),(R Z5322 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),(R Z6056 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,Z7156,Z3158,Z3158⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4588,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u106 Z1755 106),(R Z5441 u26 26),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2532 49),Z6552,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3397,Z7390,Z3397,Z3397⟩⟩,⟨⟨Z986,(R Z4817 u72 72),Z986,Z986⟩,⟨(R u109 Z1906 109),Z5575,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2752,Z6770,Z2752,Z2752⟩,⟨Z3758,Z7625,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4147 u32 32),Z7830,(R u1 Z101 1)⟩,⟨Z1234,Z5114,Z1234,Z1234⟩,⟨Z2197,(R Z5745 u32 32),Z2197,Z2197⟩,⟨Z2946,Z6995,Z2946,Z2946⟩⟩,⟨⟨(R Z323 u39 39),(R Z4435 u26 26),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1528 93),(R (R (R Z5352 u20 20) u27 27) u32 32),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6196,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R Z3232 u64 64),Z7209,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z722 u77 77),Z4701,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u103 Z1809 103),(R Z5463 u32 32),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2587 49),(R Z6604 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3501,(R (R Z7504 u24 24) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R Z1040 u92 92),(R (R Z4840 u27 27) u72 72),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1967,(R (R Z5603 u26 26) u32 32),Z1967,Z1967⟩,⟨Z2777,(R Z6825 u24 24),Z2777,Z2777⟩,⟨Z3821,(R Z7668 u24 24),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,Z7748,(R u65 Z19 65)⟩,⟨Z1127,(R Z4871 u72 72),Z1127,Z1127⟩,⟨Z2043,(R Z5646 u26 26),Z2043,Z2043⟩,⟨(R u103 Z2819 103),Z6863,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z177,Z4188,Z177,Z177⟩,⟨Z1341,(R Z5142 u32 32),Z1341,Z1341⟩,⟨(R Z2240 u111 111),Z5813,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3041,Z7039,Z3041,Z3041⟩⟩,⟨⟨(R u65 Z440 65),(R Z4512 u27 27),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1594 93),(R Z5384 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2491 49),(R Z6356 u24 24),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3312 u124 124),Z7280,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4766 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1835,(R (R Z5509 u26 26) u27 27),Z1835,Z1835⟩,⟨(R Z2651 u20 20),Z6684,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3641,(R Z7538 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4005 u32 32) u72 72),Z7777,(R u1 Z36 1)⟩,⟨Z1148,(R (R Z5075 u20 20) u26 26),Z1148,Z1148⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5675 u27 27),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2846,Z6894,Z2846,Z2846⟩⟩,⟨⟨(R Z244 u77 77),(R Z4306 u20 20),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1407 u92 92),Z5181,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u106 Z2279 106),Z5996,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u60 (R u28 Z3062 28) 60),(R Z7111 u24 24),(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4547 u32 32),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1712,Z5422,Z1712,Z1712⟩,⟨(R u113 Z2519 113),(R (R Z6464 u24 24) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3351,(R (R Z7342 u24 24) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z4801 u27 27) u72 72),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R Z1865 u104 104),(R Z5536 u32 32),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2713 113),Z6741,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3690,Z7555,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4043 u72 72),(R (R Z7807 u64 64) u104 104),(R u65 Z68 65)⟩,⟨Z1190,Z5097,Z1190,Z1190⟩,⟨(R u106 Z2178 106),(R Z5715 u32 32),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2889 u104 104),Z6957,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z293,(R Z4378 u32 32),Z293,Z293⟩,⟨(R u93 Z1488 93),(R (R Z5329 u20 20) u32 32),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,Z6080,Z2329,Z2329⟩,⟨(R Z3182 u64 64),Z7174,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4606,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1765,(R Z5445 u27 27),Z1765,Z1765⟩,⟨(R u113 Z2552 113),(R Z6565 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3451,(R Z7489 u24 24),Z3451,Z3451⟩⟩,⟨⟨Z1019,(R Z4824 u72 72),Z1019,Z1019⟩,⟨Z1936,Z5580,Z1936,Z1936⟩,⟨Z2762,(R Z6778 u64 64),Z2762,Z2762⟩,⟨Z3762,(R Z7646 u24 24),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4154,Z7835,(R u65 Z115 65)⟩,⟨Z1242,(R Z5118 u26 26),Z1242,Z1242⟩,⟨Z2210,(R Z5752 u32 32),Z2210,Z2210⟩,⟨(R u106 Z2982 106),Z7003,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4451 u26 26),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1532 93),(R (R Z5358 u20 20) u27 27),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),Z6212,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3237,(R (R Z7230 u24 24) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4707,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1819,Z5472,Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R Z6620 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3528,(R Z7508 u24 24),Z3528,Z3528⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4847 u27 27) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1971 u104 104),(R Z5608 u26 26),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2781,Z6841,Z2781,Z2781⟩,⟨Z3826,(R Z7674 u24 24),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R Z7753 u64 64),(R u65 Z23 65)⟩,⟨Z1134,(R Z4889 u72 72),Z1134,Z1134⟩,⟨Z2047,(R (R Z5653 u27 27) u32 32),Z2047,Z2047⟩,⟨(R u103 Z2823 103),(R Z6868 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4270 u20 20) u32 32),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1353,Z5148,Z1353,Z1353⟩,⟨(R u60 Z2248 60),Z5858,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3045,(R Z7083 u24 24),Z3045,Z3045⟩⟩,⟨⟨Z459,(R Z4518 u32 32),Z459,Z459⟩,⟨(R u80 Z1646 80),(R Z5389 u20 20),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2507 113),(R Z6404 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3316 u124 124),(R Z7308 u24 24),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z922,(R (R (R Z4786 u20 20) u26 26) u72 72),Z922,Z922⟩,⟨Z1840,(R Z5516 u26 26),Z1840,Z1840⟩,⟨Z2666,(R Z6700 u64 64),Z2666,Z2666⟩,⟨Z3649,(R Z7542 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4011 u72 72),Z7789,(R u1 Z40 1)⟩,⟨(R Z1171 u24 24),(R Z5079 u20 20),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2122 109),(R Z5694 u27 27),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6918,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z261,(R Z4326 u32 32),Z261,Z261⟩,⟨(R Z1411 u92 92),Z5186,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2299 45),Z6012,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 (R u28 Z3072 28) 60),Z7138,(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4552 u32 32),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1736 u42 42),Z5429,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2524 49),(R Z6480 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,(R Z7362 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z969,(R Z4807 u72 72),Z969,Z969⟩,⟨(R Z1869 u104 104),(R Z5541 u32 32),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2726 113),Z6755,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3718,(R Z7573 u24 24),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z87,(R Z4126 u20 20),(R (R Z7811 u64 64) u104 104),Z87⟩,⟨Z1197,(R Z5102 u26 26),Z1197,Z1197⟩,⟨(R u106 Z2182 106),(R Z5721 u32 32),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u49 Z2895 49),(R Z6975 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z297 u72 72),Z4399,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1493 93),(R Z5338 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),(R Z6100 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3198,Z7182,Z3198,Z3198⟩⟩,⟨⟨(R Z692 u16 16),Z4616,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1789,(R Z5452 u27 27),Z1789,Z1789⟩,⟨(R u113 Z2556 113),(R Z6572 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3458,Z7494,Z3458,Z3458⟩⟩,⟨⟨Z1027,(R (R Z4829 u26 26) u72 72),Z1027,Z1027⟩,⟨Z1945,(R (R Z5589 u26 26) u27 27),Z1945,Z1945⟩,⟨Z2769,Z6809,Z2769,Z2769⟩,⟨Z3769,(R Z7655 u24 24),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4170,Z7846,(R u65 Z125 65)⟩,⟨(R Z1251 u72 72),(R Z5125 u26 26),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2217,Z5760,Z2217,Z2217⟩,⟨(R u106 Z2992 106),(R Z7011 u104 104),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z4465 u26 26),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u93 Z1536 93),(R (R Z5363 u20 20) u32 32),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2456 u64 64),(R Z6232 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3263 u111 111),Z7248,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u80 Z819 80),Z4732,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1823,Z5479,Z1823,Z1823⟩,⟨(R u113 Z2605 113),Z6636,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3538,Z7522,Z3538,Z3538⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4853 u32 32) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1976 u104 104),(R Z5616 u26 26),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2785,(R Z6848 u104 104),Z2785,Z2785⟩,⟨Z3832,(R (R Z7684 u24 24) u64 64),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3979 u72 72),(R Z7762 u64 64),(R u65 Z27 65)⟩,⟨Z1140,(R Z4894 u72 72),Z1140,Z1140⟩,⟨(R Z2051 u39 39),(R (R Z5659 u27 27) u32 32),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2830 103),(R Z6873 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z194,(R Z4278 u20 20),Z194,Z194⟩,⟨(R Z1357 u92 92),Z5156,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5865,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R Z3049 u124 124),Z7088,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4531 u32 32),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5408 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z6428,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3320,Z7313,Z3320,Z3320⟩⟩,⟨⟨Z927,(R (R Z4790 u20 20) u72 72),Z927,Z927⟩,⟨Z1848,(R (R Z5521 u27 27) u32 32),Z1848,Z1848⟩,⟨(R Z2675 u124 124),Z6713,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3661,Z7546,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4027 u72 72),(R Z7798 u104 104),(R u1 Z44 1)⟩,⟨Z1175,(R Z5086 u20 20),Z1175,Z1175⟩,⟨(R u106 Z2166 106),(R Z5700 u27 27),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2871,(R Z6947 u24 24),Z2871,Z2871⟩⟩,⟨⟨Z267,Z4336,Z267,Z267⟩,⟨(R u29 Z1472 29),(R (R Z5316 u20 20) u32 32),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),(R Z6028 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7147 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4572,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1751,(R Z5434 u26 26),Z1751,Z1751⟩,⟨(R u49 Z2528 49),Z6536,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3385,(R Z7375 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z980,(R Z4812 u72 72),Z980,Z980⟩,⟨(R u45 Z1880 45),Z5557,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2746,(R Z6763 u64 64),Z2746,Z2746⟩,⟨Z3735,(R Z7607 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4136,Z7820,(R u1 Z91 1)⟩,⟨Z1228,Z5109,Z1228,Z1228⟩,⟨(R u106 Z2186 106),(R Z5739 u32 32),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u113 Z2933 113),(R Z6980 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z303,Z4420,Z303,Z303⟩,⟨(R u29 Z1508 29),(R (R Z5343 u20 20) u26 26),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),(R Z6168 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3207,Z7205,Z3207,Z3207⟩⟩,⟨⟨(R u80 Z708 80),Z4680,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u103 Z1798 103),(R Z5458 u32 32),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2575,Z6588,Z2575,Z2575⟩,⟨Z3495,Z7499,Z3495,Z3495⟩⟩,⟨⟨(R Z1036 u92 92),(R (R Z4836 u26 26) u72 72),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1949,(R (R Z5597 u26 26) u27 27),Z1949,Z1949⟩,⟨Z2773,(R Z6820 u24 24),Z2773,Z2773⟩,⟨Z3799,(R (R Z7662 u24 24) u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4175,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5129 u27 27),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨Z2225,Z5802,Z2225,Z2225⟩,⟨(R u60 Z3002 60),Z7016,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z366,(R (R Z4471 u27 27) u32 32),Z366,Z366⟩,⟨(R u93 Z1580 93),(R (R Z5369 u20 20) u32 32),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6256,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3298,Z7259,Z3298,Z3298⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4755 u26 26) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1827,Z5497,Z1827,Z1827⟩,⟨(R u113 Z2615 113),(R Z6652 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3591,Z7529,Z3591,Z3591⟩⟩,⟨⟨(R Z1116 u24 24),(R (R Z4858 u32 32) u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2022 103),(R Z5623 u26 26),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2802,Z6853,Z2802,Z2802⟩,⟨Z3861,Z7735,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R Z7745 u104 104),(R u1 Z4 1)⟩,⟨Z1122,(R Z4866 u72 72),Z1122,Z1122⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5642 u26 26),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u103 Z2816 103),(R Z6860 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z152 12),Z4185,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u93 Z1293 93),(R Z5137 u27 27),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2236 u111 111),Z5809,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3025 u27 27),Z7029,(R Z3025 u27 27),(R Z3025 u27 27)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4496 u27 27),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5378 u20 20),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u80 Z2480 80),Z6284,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3306,(R (R Z7271 u64 64) u104 104),Z3306,Z3306⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4762 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1832,Z5504,Z1832,Z1832⟩,⟨(R u60 Z2639 60),(R Z6672 u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3633,Z7535,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3998 u26 26) u72 72),(R Z7774 u104 104),(R u65 Z32 65)⟩,⟨Z1145,(R Z4903 u72 72),Z1145,Z1145⟩,⟨Z2083,(R Z5667 u27 27),Z2083,Z2083⟩,⟨Z2840,(R Z6883 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z232 65),(R Z4296 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1402,Z5164,Z1402,Z1402⟩,⟨(R u106 Z2269 106),Z5980,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u60 (R u28 Z3056 28) 60),Z7093,(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4538 u32 32),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5418 u26 26),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6448 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3333,Z7323,Z3333,Z3333⟩⟩,⟨⟨Z936,(R (R Z4798 u20 20) u72 72),Z936,Z936⟩,⟨Z1859,(R Z5531 u27 27),Z1859,Z1859⟩,⟨(R Z2680 u124 124),Z6725,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3675,(R Z7551 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4035 u72 72),(R Z7803 u104 104),(R u65 Z65 65)⟩,⟨Z1184,(R Z5091 u32 32),Z1184,Z1184⟩,⟨(R u106 Z2175 106),(R Z5711 u32 32),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2881,Z6953,Z2881,Z2881⟩⟩,⟨⟨Z290,Z4364,Z290,Z290⟩,⟨(R u93 Z1484 93),(R Z5326 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z6064,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3179 u64 64),(R Z7157 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4599,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u106 Z1756 106),(R Z5442 u26 26),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2549 113),Z6556,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3399,(R Z7394 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z988,(R Z4820 u72 72),Z988,Z988⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5576,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2753,(R Z6771 u104 104),Z2753,Z2753⟩,⟨Z3759,(R Z7643 u24 24),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4148 u32 32),(R Z7832 u64 64),(R u1 Z102 1)⟩,⟨Z1236,(R (R Z5115 u26 26) u27 27),Z1236,Z1236⟩,⟨Z2198,(R Z5746 u32 32),Z2198,Z2198⟩,⟨(R u60 Z2947 60),(R Z7000 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),(R Z4436 u26 26),(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨(R u93 Z1529 93),(R (R Z5353 u20 20) u27 27),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2363 109),Z6200,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3233 u64 64),Z7221,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4702,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u103 Z1810 103),Z5464,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2588 49),(R Z6608 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3505,(R Z7505 u24 24),Z3505,Z3505⟩⟩,⟨⟨(R Z1041 u92 92),(R (R Z4843 u27 27) u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1968,(R (R Z5604 u26 26) u32 32),Z1968,Z1968⟩,⟨Z2778,(R (R Z6828 u24 24) u64 64),Z2778,Z2778⟩,⟨Z3823,(R Z7669 u24 24),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,Z7749,(R u65 Z20 65)⟩,⟨Z1128,(R Z4872 u72 72),Z1128,Z1128⟩,⟨Z2044,(R Z5648 u26 26),Z2044,Z2044⟩,⟨Z2820,Z6864,Z2820,Z2820⟩⟩,⟨⟨Z183,(R Z4254 u20 20),Z183,Z183⟩,⟨Z1343,(R Z5144 u32 32),Z1343,Z1343⟩,⟨(R Z2241 u111 111),Z5816,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3042,(R Z7041 u24 24),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z446 65),(R Z4514 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5385 u20 20),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2494 49),Z6380,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3313 u124 124),(R Z7282 u64 64),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z4767 u72 72),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1836,(R (R Z5510 u26 26) u32 32),Z1836,Z1836⟩,⟨Z2660,(R Z6688 u64 64),Z2660,Z2660⟩,⟨Z3642,(R Z7539 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4006 u32 32) u72 72),(R Z7781 u64 64),(R u1 Z37 1)⟩,⟨Z1167,(R (R Z5076 u20 20) u27 27),Z1167,Z1167⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5676 u27 27),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2852,Z6903,Z2852,Z2852⟩⟩,⟨⟨Z247,(R Z4308 u20 20),Z247,Z247⟩,⟨(R Z1408 u92 92),Z5182,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6000 u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z3066 60),(R Z7114 u24 24),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4548 u32 32),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1733 u42 42),Z5425,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2521 113),(R Z6468 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3352,(R Z7354 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z962 u27 27),(R (R Z4802 u32 32) u72 72),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R Z1866 u104 104),(R Z5537 u32 32),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2714 113),(R Z6747 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3691,Z7559,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4044 u72 72),(R Z7808 u104 104),(R u65 Z69 65)⟩,⟨Z1193,Z5098,Z1193,Z1193⟩,⟨(R u106 Z2179 106),(R Z5716 u32 32),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z2890 u104 104),Z6966,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4379 u32 32),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1489 93),(R Z5330 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z6084,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3183,(R Z7176 u24 24),Z3183,Z3183⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4607,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R Z1786 u39 39),(R Z5448 u27 27),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2553 113),(R Z6567 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3452,Z7491,Z3452,Z3452⟩⟩,⟨⟨Z1021,(R Z4825 u72 72),Z1021,Z1021⟩,⟨Z1937,Z5582,Z1937,Z1937⟩,⟨Z2763,(R Z6794 u24 24),Z2763,Z2763⟩,⟨Z3763,(R (R Z7651 u24 24) u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4155,(R Z7841 u64 64),(R u65 Z116 65)⟩,⟨Z1245,(R Z5121 u26 26),Z1245,Z1245⟩,⟨Z2211,Z5755,Z2211,Z2211⟩,⟨(R u106 Z2989 106),(R Z7008 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4452 u26 26),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1533 93),(R (R Z5359 u20 20) u27 27),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2385 45),Z6216,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3242,(R Z7231 u24 24),Z3242,Z3242⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z4715,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨Z1820,Z5475,Z1820,Z1820⟩,⟨(R u113 Z2602 113),(R Z6624 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3531,(R Z7509 u24 24),Z3531,Z3531⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4848 u27 27) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1972 u104 104),(R Z5612 u26 26),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2782,Z6842,Z2782,Z2782⟩,⟨Z3827,(R Z7676 u24 24),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,Z7756,(R u65 Z24 65)⟩,⟨Z1135,(R Z4890 u72 72),Z1135,Z1135⟩,⟨Z2048,(R (R Z5654 u27 27) u32 32),Z2048,Z2048⟩,⟨(R u103 Z2827 103),Z6869,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4274 u20 20),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1354 u92 92),Z5151,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u12 Z2249 12),Z5859,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3046 u124 124),Z7085,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4519 u32 32),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u80 Z1648 80),(R Z5403 u20 20),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2508 113),Z6412,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3317,Z7310,Z3317,Z3317⟩⟩,⟨⟨Z923,(R (R (R Z4787 u20 20) u27 27) u72 72),Z923,Z923⟩,⟨Z1844,(R Z5517 u26 26),Z1844,Z1844⟩,⟨Z2667,Z6704,Z2667,Z2667⟩,⟨Z3651,(R Z7543 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4012 u72 72),(R Z7790 u64 64),(R u1 Z41 1)⟩,⟨(R Z1172 u24 24),(R Z5082 u20 20),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2128 109),(R Z5696 u27 27),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2867,(R Z6920 u24 24),Z2867,Z2867⟩⟩,⟨⟨Z262,(R Z4328 u32 32),Z262,Z262⟩,⟨Z1412,Z5188,Z1412,Z1412⟩,⟨(R u45 Z2300 45),Z6016,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7139,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u79 Z557 79),Z4556,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1737 u42 42),Z5430,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2525 49),(R Z6484 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3375,(R Z7369 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z970,(R Z4808 u72 72),Z970,Z970⟩,⟨(R Z1870 u104 104),Z5545,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2731,(R Z6756 u104 104),Z2731,Z2731⟩,⟨Z3719,(R (R Z7577 u24 24) u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z88,Z4130,(R (R Z7817 u64 64) u104 104),Z88⟩,⟨Z1198,(R Z5103 u27 27),Z1198,Z1198⟩,⟨(R u106 Z2183 106),(R Z5723 u32 32),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u113 Z2921 113),(R Z6977 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z298,Z4402,Z298,Z298⟩,⟨(R u93 Z1495 93),(R (R (R Z5340 u20 20) u26 26) u27 27),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),Z6132,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3199,(R Z7187 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R Z693 u16 16),Z4619,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1791 u39 39),(R Z5453 u27 27),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2557 113),Z6576,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3488,Z7495,Z3488,Z3488⟩⟩,⟨⟨Z1028,(R (R Z4832 u26 26) u72 72),Z1028,Z1028⟩,⟨Z1946,(R (R Z5592 u26 26) u27 27),Z1946,Z1946⟩,⟨Z2770,Z6811,Z2770,Z2770⟩,⟨Z3771,(R (R Z7659 u24 24) u64 64),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4171,(R Z7848 u64 64),(R u65 Z126 65)⟩,⟨(R Z1252 u72 72),(R Z5126 u26 26),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2219,Z5775,Z2219,Z2219⟩,⟨(R Z2994 u124 124),(R Z7013 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z354,(R Z4467 u26 26),Z354,Z354⟩,⟨Z1552,(R (R Z5364 u20 20) u32 32),Z1552,Z1552⟩,⟨(R Z2457 u16 16),Z6244,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3292,Z7251,Z3292,Z3292⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4752 u20 20) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1824,Z5480,Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z6640,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3540,(R Z7523 u104 104),Z3540,Z3540⟩⟩,⟨⟨Z1091,(R (R Z4854 u32 32) u72 72),Z1091,Z1091⟩,⟨(R u103 Z2015 103),(R Z5619 u26 26),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2786,Z6849,Z2786,Z2786⟩,⟨Z3854,(R (R Z7687 u24 24) u64 64),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3980 u72 72),(R Z7769 u104 104),(R u65 Z28 65)⟩,⟨Z1141,(R Z4896 u72 72),Z1141,Z1141⟩,⟨(R Z2052 u39 39),(R (R Z5661 u27 27) u32 32),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2831,Z6876,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z195 1),(R Z4279 u20 20),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1358,Z5159,Z1358,Z1358⟩,⟨(R u60 Z2259 60),Z5868,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3050 u124 124),Z7089,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4534 u32 32),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5410 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),Z6432,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3321,Z7314,Z3321,Z3321⟩⟩,⟨⟨Z929,(R (R Z4793 u20 20) u72 72),Z929,Z929⟩,⟨Z1852,(R Z5523 u27 27),Z1852,Z1852⟩,⟨(R Z2676 u124 124),(R Z6719 u24 24),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3665,Z7547,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4028 u72 72),(R Z7799 u104 104),(R u1 Z45 1)⟩,⟨Z1178,(R Z5087 u20 20),Z1178,Z1178⟩,⟨(R u106 Z2170 106),(R Z5701 u27 27),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2873,Z6949,Z2873,Z2873⟩⟩,⟨⟨Z269,Z4350,Z269,Z269⟩,⟨(R u29 Z1474 29),(R Z5317 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),Z6036,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7151 u64 64) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z569 12),Z4576,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u106 Z1752 106),(R Z5437 u26 26),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2529 49),(R Z6540 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3392,(R (R Z7376 u64 64) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z983,(R (R Z4813 u26 26) u72 72),Z983,Z983⟩,⟨(R Z1894 u39 39),Z5558,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2748,Z6765,Z2748,Z2748⟩,⟨Z3737,(R (R Z7611 u64 64) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4139 u26 26),(R Z7822 u64 64),(R u1 Z92 1)⟩,⟨Z1229,Z5110,Z1229,Z1229⟩,⟨(R u106 Z2187 106),(R Z5741 u32 32),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2934 113),(R (R Z6981 u24 24) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z306,(R (R Z4426 u26 26) u32 32),Z306,Z306⟩,⟨(R u29 Z1509 29),(R (R Z5346 u20 20) u26 26),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),Z6172,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3208,Z7206,Z3208,Z3208⟩⟩,⟨⟨(R u80 Z710 80),Z4687,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1799,(R Z5459 u32 32),Z1799,Z1799⟩,⟨(R u49 Z2576 49),Z6592,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3496,(R Z7500 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R Z1037 u92 92),(R (R Z4837 u26 26) u72 72),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1950,(R (R Z5598 u26 26) u32 32),Z1950,Z1950⟩,⟨Z2774,(R (R Z6821 u24 24) u104 104),Z2774,Z2774⟩,⟨Z3810,(R (R Z7663 u24 24) u104 104),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4176,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),(R Z5132 u27 27),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2229,Z5803,Z2229,Z2229⟩,⟨(R u60 Z3005 60),Z7017,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4476 u27 27),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1581 93),(R (R Z5371 u20 20) u32 32),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6260,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3299,(R Z7264 u64 64),Z3299,Z3299⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4756 u27 27) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1828,Z5498,Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z6656,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3596,(R Z7530 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4859 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R Z5624 u26 26),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R Z2808 u39 39),(R Z6855 u64 64),(R Z2808 u39 39),(R Z2808 u39 39)⟩,⟨Z3866,(R Z7740 u64 64),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3877,(R Z7746 u104 104),(R u1 Z8 1)⟩,⟨Z1124,(R Z4867 u72 72),Z1124,Z1124⟩,⟨Z2041,(R Z5643 u26 26),Z2041,Z2041⟩,⟨Z2817,(R Z6861 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u12 Z159 12),Z4186,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u93 Z1299 93),(R Z5138 u32 32),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2237 u111 111),Z5810,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3037,(R Z7030 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u1 Z414 1),(R Z4507 u27 27),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1592 93),(R Z5380 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2482 u104 104) u111 111),Z6288,(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,⟨Z3310,Z7272,Z3310,Z3310⟩⟩,⟨⟨Z883,(R Z4763 u72 72),Z883,Z883⟩,⟨Z1833,Z5505,Z1833,Z1833⟩,⟨(R u60 Z2642 60),Z6676,(R u60 Z2642 60),(R u60 Z2642 60)⟩,⟨Z3635,Z7536,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4002 u27 27) u72 72),(R (R Z7775 u64 64) u104 104),(R u65 Z34 65)⟩,⟨Z1146,(R Z5073 u20 20),Z1146,Z1146⟩,⟨(R u45 Z2096 45),(R Z5671 u27 27),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2841,Z6887,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z233 65),(R Z4298 u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1404,Z5178,Z1404,Z1404⟩,⟨(R u106 Z2270 106),(R Z5984 u24 24),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u60 Z3060 60),(R Z7094 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4539 u32 32),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5419 u27 27),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6456 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3335,(R Z7334 u24 24),Z3335,Z3335⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R Z4799 u72 72),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1860,(R Z5532 u32 32),Z1860,Z1860⟩,⟨(R u49 Z2682 49),(R Z6730 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3677,Z7552,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4036 u72 72),(R Z7805 u104 104),(R u65 Z66 65)⟩,⟨Z1186,Z5093,Z1186,Z1186⟩,⟨(R u106 Z2176 106),(R Z5712 u32 32),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2884,Z6955,Z2884,Z2884⟩⟩,⟨⟨Z291,Z4368,Z291,Z291⟩,⟨(R u93 Z1485 93),(R (R Z5327 u20 20) u26 26),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6068,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3180 u64 64),Z7158,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4600,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u106 Z1758 106),(R (R Z5443 u27 27) u32 32),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2550 113),Z6560,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3433,(R Z7396 u64 64),Z3433,Z3433⟩⟩,⟨⟨Z1016,(R Z4821 u72 72),Z1016,Z1016⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5577,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2754,Z6772,Z2754,Z2754⟩,⟨Z3760,(R (R Z7644 u24 24) u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4151,Z7833,(R u1 Z103 1)⟩,⟨Z1238,(R (R Z5116 u26 26) u32 32),Z1238,Z1238⟩,⟨Z2199,(R Z5748 u32 32),Z2199,Z2199⟩,⟨(R u106 Z2978 106),(R Z7001 u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R Z4447 u26 26),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨(R u93 Z1530 93),(R (R Z5354 u20 20) u27 27),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2364 109),(R Z6204 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3234 u64 64),(R Z7228 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4703,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1815,Z5467,Z1815,Z1815⟩,⟨(R u49 Z2589 49),(R Z6612 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3506,(R Z7506 u24 24),Z3506,Z3506⟩⟩,⟨⟨Z1042,(R (R Z4844 u27 27) u72 72),Z1042,Z1042⟩,⟨Z1969,(R (R Z5606 u26 26) u32 32),Z1969,Z1969⟩,⟨Z2779,Z6839,Z2779,Z2779⟩,⟨Z3824,(R Z7671 u24 24),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,Z7751,(R u65 Z21 65)⟩,⟨Z1131,(R Z4874 u72 72),Z1131,Z1131⟩,⟨Z2045,(R Z5649 u26 26),Z2045,Z2045⟩,⟨(R u103 Z2821 103),Z6865,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4258 u20 20),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1350,(R Z5146 u32 32),Z1350,Z1350⟩,⟨Z2242,Z5853,Z2242,Z2242⟩,⟨Z3043,Z7054,Z3043,Z3043⟩⟩,⟨⟨(R u65 Z447 65),(R Z4515 u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u80 Z1640 80),(R Z5386 u20 20),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2505 49),Z6384,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3314,Z7285,Z3314,Z3314⟩⟩,⟨⟨Z920,(R (R Z4784 u20 20) u72 72),Z920,Z920⟩,⟨Z1837,(R Z5512 u26 26),Z1837,Z1837⟩,⟨Z2661,Z6692,Z2661,Z2661⟩,⟨Z3644,(R Z7540 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4007 u32 32) u72 72),Z7784,(R u1 Z38 1)⟩,⟨(R Z1169 u24 24),(R (R Z5077 u20 20) u32 32),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5678 u27 27),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6905 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z249,(R Z4312 u20 20),Z249,Z249⟩,⟨(R Z1409 u92 92),Z5183,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2297 45),Z6004,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 (R u28 Z3067 28) 60),(R (R Z7117 u24 24) u64 64),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4550 u32 32),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1734 u42 42),Z5426,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2522,(R Z6472 u24 24),Z2522,Z2522⟩,⟨Z3357,Z7355,Z3357,Z3357⟩⟩,⟨⟨Z967,(R Z4803 u72 72),Z967,Z967⟩,⟨(R Z1867 u104 104),(R Z5538 u32 32),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2719 113),Z6748,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3697,(R Z7566 u64 64),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4047 u72 72),(R Z7809 u104 104),(R u65 Z70 65)⟩,⟨Z1195,Z5100,Z1195,Z1195⟩,⟨(R u106 Z2180 106),(R Z5719 u32 32),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z2891 u104 104),(R Z6973 u24 24),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4380 u32 32),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1490 93),(R Z5334 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),Z6092,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3195,(R Z7180 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4608,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1787 u39 39),(R Z5449 u27 27),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2554 113),(R Z6568 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3455,Z7492,Z3455,Z3455⟩⟩,⟨⟨Z1022,(R (R (R Z4827 u26 26) u32 32) u72 72),Z1022,Z1022⟩,⟨Z1940,Z5586,Z1940,Z1940⟩,⟨Z2764,(R Z6798 u104 104),Z2764,Z2764⟩,⟨Z3764,(R (R Z7652 u24 24) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4156,(R Z7842 u64 64),(R u65 Z117 65)⟩,⟨(R Z1248 u72 72),(R Z5122 u26 26),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2212,Z5757,Z2212,Z2212⟩,⟨Z2990,(R Z7009 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z4456 u26 26),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u93 Z1534 93),(R (R Z5361 u20 20) u27 27),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2394 45),Z6224,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3260 u111 111),(R Z7232 u24 24),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z4716,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨Z1821,Z5476,Z1821,Z1821⟩,⟨(R u113 Z2603 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3533,(R Z7510 u24 24),Z3533,Z3533⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4849 u32 32) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1974 u104 104),(R Z5613 u26 26),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2783,Z6843,Z2783,Z2783⟩,⟨Z3829,(R Z7680 u24 24),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R Z7758 u64 64),(R u65 Z25 65)⟩,⟨Z1137,(R Z4892 u72 72),Z1137,Z1137⟩,⟨Z2049,(R (R Z5657 u27 27) u32 32),Z2049,Z2049⟩,⟨Z2828,Z6871,Z2828,Z2828⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z4276 u20 20),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1355 u92 92),Z5152,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u60 Z2250 60),Z5862,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3047 u124 124),Z7086,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u12 Z470 12),(R Z4520 u32 32),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u80 Z1652 80),(R Z5406 u20 20),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2509 113),Z6416,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3318,Z7311,Z3318,Z3318⟩⟩,⟨⟨Z924,(R (R (R Z4788 u20 20) u32 32) u72 72),Z924,Z924⟩,⟨Z1846,(R Z5519 u26 26),Z1846,Z1846⟩,⟨Z2670,(R Z6708 u64 64),Z2670,Z2670⟩,⟨Z3654,(R Z7544 u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4015 u72 72),(R Z7796 u64 64),(R u1 Z42 1)⟩,⟨(R Z1173 u24 24),(R Z5083 u20 20),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u106 Z2164 106),(R Z5697 u27 27),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2868,(R Z6931 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z263,Z4334,Z263,Z263⟩,⟨(R u29 Z1468 29),Z5189,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),Z6020,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7145 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z562 u76 76),Z4567,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u106 Z1749 106),(R (R Z5432 u26 26) u32 32),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2526 49),(R Z6488 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3382,(R Z7370 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z971,(R Z4809 u72 72),Z971,Z971⟩,⟨Z1871,Z5553,Z1871,Z1871⟩,⟨Z2734,Z6757,Z2734,Z2734⟩,⟨Z3722,(R Z7589 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4132,Z7818,(R u1 Z89 1)⟩,⟨Z1199,(R Z5104 u32 32),Z1199,Z1199⟩,⟨(R u106 Z2184 106),(R Z5724 u32 32),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u113 Z2927 113),(R Z6978 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4404,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1497 93),(R (R (R Z5341 u20 20) u26 26) u32 32),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2339 45),Z6148,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3205,Z7202,Z3205,Z3205⟩⟩,⟨⟨(R Z694 u16 16),Z4620,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u103 Z1796 103),(R Z5454 u32 32),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2558 113),Z6580,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3489,Z7497,Z3489,Z3489⟩⟩,⟨⟨Z1031,(R (R Z4833 u26 26) u72 72),Z1031,Z1031⟩,⟨Z1947,(R (R Z5593 u26 26) u27 27),Z1947,Z1947⟩,⟨Z2771,(R Z6817 u64 64),Z2771,Z2771⟩,⟨Z3793,(R (R Z7660 u24 24) u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4172,(R Z7852 u64 64),(R u65 Z127 65)⟩,⟨(R Z1253 u72 72),(R (R Z5127 u27 27) u32 32),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2223,Z5778,Z2223,Z2223⟩,⟨Z2999,(R Z7014 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z357,(R Z4468 u26 26),Z357,Z357⟩,⟨Z1553,(R (R Z5367 u20 20) u32 32),Z1553,Z1553⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6248 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3293,(R Z7256 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4753 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1825,Z5494,Z1825,Z1825⟩,⟨(R u113 Z2613 113),Z6644,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3559,Z7524,Z3559,Z3559⟩⟩,⟨⟨Z1095,(R (R Z4855 u32 32) u72 72),Z1095,Z1095⟩,⟨(R u103 Z2016 103),(R Z5620 u26 26),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2787,Z6850,Z2787,Z2787⟩,⟨Z3856,(R Z7733 u104 104),Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3986 u20 20) u72 72),(R Z7770 u104 104),(R u65 Z29 65)⟩,⟨Z1142,(R Z4897 u72 72),Z1142,Z1142⟩,⟨(R Z2053 u39 39),(R (R Z5662 u27 27) u32 32),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2832 103),(R Z6877 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4280 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1359 u92 92),Z5160,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u12 Z2260 12),Z5956,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3051,Z7090,Z3051,Z3051⟩⟩,⟨⟨Z502,(R Z4535 u32 32),Z502,Z502⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5411 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),Z6436,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3325,Z7315,Z3325,Z3325⟩⟩,⟨⟨Z932,(R (R Z4794 u20 20) u72 72),Z932,Z932⟩,⟨Z1853,(R Z5526 u27 27),Z1853,Z1853⟩,⟨Z2677,Z6722,Z2677,Z2677⟩,⟨Z3671,Z7548,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4030 u72 72),(R Z7800 u104 104),(R u65 Z62 65)⟩,⟨Z1179,Z5088,Z1179,Z1179⟩,⟨(R u106 Z2171 106),(R Z5703 u27 27),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2875,Z6950,Z2875,Z2875⟩⟩,⟨⟨Z281,Z4352,Z281,Z281⟩,⟨(R u29 Z1475 29),(R Z5318 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2315 109),Z6048,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7152,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4583,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u106 Z1753 106),(R Z5438 u26 26),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2530 49),Z6544,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3393,(R Z7382 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z984,(R (R Z4814 u27 27) u72 72),Z984,Z984⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5572,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2749,Z6766,Z2749,Z2749⟩,⟨Z3741,(R Z7617 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4143 u27 27),Z7823,(R u1 Z99 1)⟩,⟨Z1231,Z5111,Z1231,Z1231⟩,⟨(R u106 Z2188 106),(R Z5742 u32 32),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u113 Z2939 113),(R Z6993 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z4427 u26 26) u32 32),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u29 Z1510 29),(R (R Z5347 u20 20) u26 26),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6184,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3209,(R Z7207 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u80 Z711 80),Z4691,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1800,(R Z5460 u32 32),Z1800,Z1800⟩,⟨(R u49 Z2578 49),Z6596,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3498,(R Z7502 u24 24),Z3498,Z3498⟩⟩,⟨⟨Z1038,(R (R (R Z4838 u27 27) u32 32) u72 72),Z1038,Z1038⟩,⟨Z1956,(R (R Z5599 u26 26) u32 32),Z1956,Z1956⟩,⟨Z2775,(R Z6822 u24 24),Z2775,Z2775⟩,⟨Z3813,(R (R (R Z7666 u24 24) u64 64) u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z139,Z4182,Z139,Z139⟩,⟨(R u93 Z1286 93),(R Z5133 u27 27),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2230,Z5805,Z2230,Z2230⟩,⟨(R u60 Z3007 60),Z7018,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4478 u27 27),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z5372 u20 20) u32 32),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨Z2473,(R Z6264 u104 104),Z2473,Z2473⟩,⟨Z3300,(R Z7265 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4757 u32 32) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1829,Z5499,Z1829,Z1829⟩,⟨(R u113 Z2617 113),Z6660,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3613,(R Z7531 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4862 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R Z5638 u26 26),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R Z2810 u39 39),(R Z6856 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3868,(R Z7741 u104 104),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R (R Z7747 u64 64) u104 104),(R u1 Z18 1)⟩,⟨Z1125,(R Z4870 u72 72),Z1125,Z1125⟩,⟨Z2042,(R Z5645 u26 26),Z2042,Z2042⟩,⟨Z2818,(R (R Z6862 u64 64) u104 104),Z2818,Z2818⟩⟩,⟨⟨(R Z164 u20 20),Z4187,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1304,(R Z5139 u32 32),Z1304,Z1304⟩,⟨(R Z2238 u111 111),Z5812,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3038,(R Z7036 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u65 Z434 65),(R Z4511 u27 27),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5381 u20 20),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2490 49),(R Z6292 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3311 u124 124),Z7278,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R Z4764 u72 72),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1834,Z5508,Z1834,Z1834⟩,⟨(R u60 Z2645 60),Z6680,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3639,Z7537,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4003 u27 27) u72 72),Z7776,Z35⟩,⟨Z1147,(R Z5074 u20 20),Z1147,Z1147⟩,⟨(R Z2107 u42 42),(R Z5674 u27 27),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2843,(R Z6889 u24 24),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z239 65),(R Z4300 u20 20),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1406,Z5179,Z1406,Z1406⟩,⟨Z2273,Z5992,Z2273,Z2273⟩,⟨(R u60 (R u28 Z3061 28) 60),(R (R Z7110 u24 24) u104 104),(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨Z512,(R Z4546 u32 32),Z512,Z512⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5420 u32 32),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6460 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3337,(R Z7336 u24 24),Z3337,Z3337⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4800 u26 26) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1864,(R Z5533 u32 32),Z1864,Z1864⟩,⟨(R u113 Z2708 113),(R Z6736 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3689,Z7554,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4042 u72 72),(R Z7806 u104 104),(R u65 Z67 65)⟩,⟨Z1187,Z5096,Z1187,Z1187⟩,⟨(R u106 Z2177 106),(R Z5713 u32 32),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2887 u104 104),Z6956,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z292,(R Z4374 u27 27),Z292,Z292⟩,⟨(R u93 Z1486 93),(R (R Z5328 u20 20) u27 27),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z6072 u104 104),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R Z3181 u64 64),Z7165,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4602,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1761,(R Z5444 u27 27),Z1761,Z1761⟩,⟨(R u113 Z2551 113),Z6564,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3434,(R Z7397 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z1018,(R Z4822 u72 72),Z1018,Z1018⟩,⟨Z1924,Z5579,Z1924,Z1924⟩,⟨Z2757,Z6773,Z2757,Z2757⟩,⟨Z3761,(R Z7645 u24 24),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4152,Z7834,(R u1 Z104 1)⟩,⟨Z1240,(R Z5117 u26 26),Z1240,Z1240⟩,⟨Z2209,(R Z5749 u32 32),Z2209,Z2209⟩,⟨Z2979,Z7002,Z2979,Z2979⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4450 u26 26),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u93 Z1531 93),(R (R Z5357 u20 20) u27 27),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2365 109),Z6208,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3235 u64 64),(R Z7229 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4704,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1818,Z5471,Z1818,Z1818⟩,⟨(R u49 Z2590 49),(R Z6616 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3527,(R Z7507 u24 24),Z3527,Z3527⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4845 u27 27) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1970,(R (R Z5607 u26 26) u32 32),Z1970,Z1970⟩,⟨Z2780,(R Z6840 u104 104),Z2780,Z2780⟩,⟨Z3825,(R (R Z7672 u24 24) u64 64),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,Z7752,(R u65 Z22 65)⟩,⟨Z1133,(R Z4875 u72 72),Z1133,Z1133⟩,⟨Z2046,(R Z5652 u26 26),Z2046,Z2046⟩,⟨Z2822,Z6867,Z2822,Z2822⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4262 u20 20) u26 26),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1352,(R Z5147 u32 32),Z1352,Z1352⟩,⟨Z2247,Z5855,Z2247,Z2247⟩,⟨Z3044,Z7082,Z3044,Z3044⟩⟩,⟨⟨(R Z455 u77 77),(R Z4516 u32 32),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u80 Z1642 80),(R Z5388 u20 20),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2506 113),(R Z6400 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3315 u124 124),Z7307,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z921,(R (R Z4785 u20 20) u72 72),Z921,Z921⟩,⟨Z1838,(R Z5515 u26 26),Z1838,Z1838⟩,⟨Z2664,Z6696,Z2664,Z2664⟩,⟨Z3645,(R Z7541 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4008 u32 32) u72 72),(R Z7786 u64 64),(R u1 Z39 1)⟩,⟨(R Z1170 u24 24),(R Z5078 u20 20),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2121 109),(R Z5679 u27 27),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6911,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z256,(R Z4318 u26 26),Z256,Z256⟩,⟨(R Z1410 u92 92),Z5185,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2298 45),Z6008,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 (R u28 Z3068 28) 60),(R Z7137 u104 104),(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4551 u32 32),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1735,Z5427,Z1735,Z1735⟩,⟨(R u49 Z2523 49),(R Z6476 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3359,(R Z7361 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z968,(R Z4804 u72 72),Z968,Z968⟩,⟨Z1868,(R Z5540 u32 32),Z1868,Z1868⟩,⟨(R u113 Z2720 113),(R Z6752 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3716,(R Z7571 u24 24),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4048 u72 72),(R Z7810 u104 104),(R u65 Z71 65)⟩,⟨Z1196,Z5101,Z1196,Z1196⟩,⟨(R u106 Z2181 106),(R Z5720 u32 32),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z2892 u104 104),(R (R Z6974 u24 24) u104 104),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R Z296 u72 72),Z4388,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1492 93),(R Z5335 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),Z6096,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3196,Z7181,Z3196,Z3196⟩⟩,⟨⟨Z671,Z4615,Z671,Z671⟩,⟨(R Z1788 u39 39),(R Z5450 u27 27),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2555 113),(R Z6569 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3456,(R Z7493 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z1025,(R (R Z4828 u26 26) u72 72),Z1025,Z1025⟩,⟨Z1943,(R (R (R Z5587 u26 26) u27 27) u32 32),Z1943,Z1943⟩,⟨Z2768,Z6799,Z2768,Z2768⟩,⟨Z3765,(R Z7653 u24 24),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4167,Z7844,(R u65 Z118 65)⟩,⟨(R Z1250 u72 72),(R Z5123 u26 26),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2214,Z5759,Z2214,Z2214⟩,⟨(R u106 Z2991 106),(R Z7010 u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4464 u26 26),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1535 93),(R (R Z5362 u20 20) u27 27),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,Z6228,Z2435,Z2435⟩,⟨(R Z3261 u111 111),(R (R Z7237 u24 24) u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4731,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨Z1822,Z5477,Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z6632,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3536,(R (R Z7511 u24 24) u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4850 u32 32) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1975,(R Z5615 u26 26),Z1975,Z1975⟩,⟨Z2784,(R Z6847 u64 64),Z2784,Z2784⟩,⟨Z3830,(R (R Z7681 u24 24) u64 64),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3978 u72 72),Z7761,(R u65 Z26 65)⟩,⟨Z1139,(R Z4893 u72 72),Z1139,Z1139⟩,⟨Z2050,(R (R Z5658 u27 27) u32 32),Z2050,Z2050⟩,⟨(R u103 Z2829 103),Z6872,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4277 u20 20),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1356 u92 92),Z5155,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u12 Z2251 12),Z5864,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3048 u124 124),(R Z7087 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z491,(R Z4530 u32 32),Z491,Z491⟩,⟨(R Z1654 u92 92),(R Z5407 u20 20),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2510 113),Z6424,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3319,(R Z7312 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z926,(R (R Z4789 u20 20) u72 72),Z926,Z926⟩,⟨Z1847,(R Z5520 u26 26),Z1847,Z1847⟩,⟨Z2673,(R Z6712 u64 64),Z2673,Z2673⟩,⟨Z3656,(R (R Z7545 u64 64) u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4016 u72 72),(R Z7797 u104 104),(R u1 Z43 1)⟩,⟨Z1174,(R Z5084 u20 20),Z1174,Z1174⟩,⟨(R u106 Z2165 106),(R Z5698 u27 27),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2870,Z6946,Z2870,Z2870⟩⟩,⟨⟨Z265,Z4335,Z265,Z265⟩,⟨(R u29 Z1470 29),Z5192,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2306 45),Z6024,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7146 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z567 12),Z4568,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1750,(R Z5433 u26 26),Z1750,Z1750⟩,⟨(R u49 Z2527 49),(R (R Z6492 u24 24) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3384,(R Z7372 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z979,(R Z4811 u72 72),Z979,Z979⟩,⟨(R u45 Z1879 45),Z5555,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2736,Z6758,Z2736,Z2736⟩,⟨Z3733,(R Z7605 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4134,Z7819,(R u1 Z90 1)⟩,⟨Z1200,Z5106,Z1200,Z1200⟩,⟨(R u106 Z2185 106),(R Z5738 u32 32),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2928 113),(R Z6979 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z300,Z4416,Z300,Z300⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5342 u20 20) u26 26),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6152,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3206,(R Z7203 u24 24),Z3206,Z3206⟩⟩,⟨⟨(R Z695 u16 16),Z4679,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u103 Z1797 103),(R Z5455 u32 32),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2574,Z6584,Z2574,Z2574⟩,⟨Z3491,Z7498,Z3491,Z3491⟩⟩,⟨⟨Z1034,(R (R Z4834 u26 26) u72 72),Z1034,Z1034⟩,⟨Z1948,(R (R Z5596 u26 26) u27 27),Z1948,Z1948⟩,⟨Z2772,(R Z6819 u24 24),Z2772,Z2772⟩,⟨Z3794,(R (R Z7661 u24 24) u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4174,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,(R Z5128 u27 27),Z1254,Z1254⟩,⟨Z2224,Z5781,Z2224,Z2224⟩,⟨(R u60 Z3000 60),(R (R Z7015 u64 64) u104 104),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z360,(R (R Z4470 u27 27) u32 32),Z360,Z360⟩,⟨(R u29 Z1568 29),(R (R Z5368 u20 20) u32 32),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6255,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3294,(R Z7257 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4754 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1826,Z5495,Z1826,Z1826⟩,⟨(R u113 Z2614 113),Z6648,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3589,Z7525,Z3589,Z3589⟩⟩,⟨⟨Z1114,(R (R Z4857 u32 32) u72 72),Z1114,Z1114⟩,⟨(R u103 Z2019 103),(R Z5621 u26 26),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2796,Z6851,Z2796,Z2796⟩,⟨Z3860,Z7734,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3992 u72 72),(R Z7771 u104 104),(R u65 Z30 65)⟩,⟨Z1143,(R Z4899 u72 72),Z1143,Z1143⟩,⟨(R Z2055 u39 39),(R Z5663 u27 27),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2833 103),(R Z6880 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4292 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1400,Z5161,Z1400,Z1400⟩,⟨(R u60 (R u12 Z2261 12) 60),Z5964,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3054 60),Z7091,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4536 u32 32),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5413 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),Z6440,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3328,Z7318,Z3328,Z3328⟩⟩,⟨⟨Z933,(R (R Z4795 u20 20) u72 72),Z933,Z933⟩,⟨Z1854,(R Z5527 u27 27),Z1854,Z1854⟩,⟨(R Z2678 u124 124),(R Z6723 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3672,Z7549,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4031 u72 72),(R Z7801 u104 104),(R u65 Z63 65)⟩,⟨Z1180,(R Z5089 u26 26),Z1180,Z1180⟩,⟨(R u106 Z2172 106),(R Z5707 u27 27),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2877,(R Z6951 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z282,Z4356,Z282,Z282⟩,⟨(R u29 Z1477 29),(R Z5321 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z6052,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7155,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z574 12),Z4584,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1754,(R Z5439 u26 26),Z1754,Z1754⟩,⟨(R u49 Z2531 49),Z6548,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3395,(R Z7387 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z985,(R (R Z4815 u32 32) u72 72),Z985,Z985⟩,⟨(R u109 Z1905 109),Z5573,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2750,(R Z6767 u24 24),Z2750,Z2750⟩,⟨Z3756,Z7618,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4146 u32 32),Z7825,(R u1 Z100 1)⟩,⟨Z1232,Z5113,Z1232,Z1232⟩,⟨Z2189,(R Z5743 u32 32),Z2189,Z2189⟩,⟨Z2942,Z6994,Z2942,Z2942⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R (R Z4428 u26 26) u32 32),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨(R u93 Z1527 93),(R (R Z5350 u20 20) u26 26),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6188 u24 24),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3211,Z7208,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z712 80),Z4692,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u103 Z1808 103),(R Z5462 u32 32),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2579 49),(R Z6600 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3500,(R Z7503 u24 24),Z3500,Z3500⟩⟩,⟨⟨(R Z1039 u92 92),(R (R Z4839 u27 27) u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1957,(R (R Z5602 u26 26) u32 32),Z1957,Z1957⟩,⟨Z2776,(R Z6824 u24 24),Z2776,Z2776⟩,⟨Z3818,(R Z7667 u24 24),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z141,Z4183,Z141,Z141⟩,⟨(R u93 Z1287 93),(R Z5134 u27 27),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2231,Z5806,Z2231,Z2231⟩,⟨Z3011,Z7020,Z3011,Z3011⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4492 u27 27),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1583 93),(R Z5373 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2474 80),Z6268,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3304,(R Z7266 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4758 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1830,Z5501,Z1830,Z1830⟩,⟨Z2626,Z6664,Z2626,Z2626⟩,⟨Z3620,Z7532,Z3620,Z3620⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4863 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R Z5639 u26 26),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R Z2813 u39 39),(R Z6857 u104 104),(R Z2813 u39 39),(R Z2813 u39 39)⟩,⟨Z3873,(R Z7742 u104 104),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38191 ok38191)
