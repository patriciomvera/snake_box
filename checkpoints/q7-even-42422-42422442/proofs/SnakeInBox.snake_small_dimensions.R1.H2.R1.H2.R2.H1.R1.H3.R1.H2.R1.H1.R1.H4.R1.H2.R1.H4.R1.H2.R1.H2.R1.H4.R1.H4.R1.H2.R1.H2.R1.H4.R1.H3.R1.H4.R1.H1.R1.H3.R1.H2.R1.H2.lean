import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s32618 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522871) (lf 936831191771381782) (lf 90117)) (node (lf 15772016811) (lf 1008922877850550356) (lf 15772016811) (lf 15772016811)) (node (lf 12027736550504384708614) (lf 9372080992216517935150) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693637) (lf 1062963871671484496) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3309941) (lf 7674674293757002055728) (lf 1155085)) (node (lf 1450033) (lf 963869282075574288) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 9298167936022699835476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960495) (lf 1071946880395362340) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516339626131) (lf 900827138327379996) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730988573316399126) (lf 7822239228152575868956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 792718756098211854) (lf 1761367) (lf 1761367)) (node (lf 13798732086116386390102) (lf 5534689831825006821388) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10551960982613777399830) (lf 1008913530592428078) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 9371900839435329765406) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 828753601303609382) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 6494001589552452780046) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3260743) (lf 792723700276658212) (lf 1597587)) (node (lf 97318390292621) (lf 1144037461594194016) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874309) (lf 8265096207105371308084) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 1130537662861443182) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093893) (lf 3408255) (lf 8707800052675719594040) (lf 112710479093893)) (node (lf 12148170899) (lf 954875276826345488) (lf 12148170899) (lf 12148170899)) (node (lf 1071978771065159822) (lf 91269868093478) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7449944145) (lf 96766150770736) (lf 7449944145) (lf 7449944145))) (node (node (lf 2080563207) (lf 783715955963707422) (lf 2080563207) (lf 2080563207)) (node (lf 9076653869361651826838) (lf 7896161312436369653788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 792718756500865044) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805995245751) (lf 6789140486433576091660) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1400995) (lf 1135014320561684532) (lf 1400995) (lf 1400995)) (node (lf 2089151) (lf 7822239236948668891180) (lf 2089151) (lf 2089151)) (node (lf 6510338135) (lf 1130504673351368752) (lf 6510338135) (lf 6510338135)) (node (lf 3490065) (lf 738671708655091732) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3473749) (lf 8781532974780047196196) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 1144000075715018768) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044949476249747652) (lf 9371864823832450269238) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 860233) (lf 675621317093015572) (lf 860233) (lf 860233))) (node (node (lf 9961448981879765196806) (lf 107214597963792) (lf 9076843033735778336848) (lf 9961448981879765196806)) (node (lf 93091568025198314593337380) (lf 6641539521041959993372) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206729) (lf 129752775065708) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 936856483760046148) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870386419851398) (lf 963877533244899358) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 516123) (lf 9297933719155262193694) (lf 516123) (lf 516123)) (node (lf 5973385289) (lf 747682760361295894) (lf 5973385289) (lf 5973385289)) (node (lf 2072827) (lf 7231952416195958210572) (lf 2072827) (lf 2072827))) (node (node (lf 3691372583) (lf 1135007172595253302) (lf 3691372583) (lf 3691372583)) (node (lf 680003) (lf 9298122878036193493036) (lf 680003) (lf 680003)) (node (lf 6510338137) (lf 1107982275759226928) (lf 6510338137) (lf 6510338137)) (node (lf 3440927) (lf 9002839851673342902292) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 6789194543922755797030) (lf 11208417415)) (node (lf 131403519221931) (lf 954857684640038928) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928820162573) (lf 9371909869724328706120) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 891795198718820374) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1543675923) (lf 138551552344080) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 9297933718055750565916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 882790748511567884) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 1062963870396416080) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269907) (lf 954857689941966892) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 7896026205547059920926) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 747687708499165220) (lf 1827019) (lf 1827019)) (node (lf 1148555360443678942) (lf 6051207674188580175886) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 7046897703) (lf 954875276826345539) (lf 7046897703) (lf 7046897703)) (node (lf 117111478853765) (lf 9298059828740921819182) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 1044942876092203076) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 8707601875600417259542) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 9076861016248450646038) (lf 1138821)) (node (lf 59926403964965) (lf 1144030862041055299) (lf 59926403964965) (lf 59926403964965)) (node (lf 127008023060679) (lf 9371765743541136310324) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 1130538760359821392) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143932939) (lf 3252619) (lf 9002839867066505691184) (lf 42333143932939)) (node (lf 3288719377) (lf 900819985864507408) (lf 3288719377) (lf 3288719377)) (node (lf 14966988999) (lf 9371954913417183887446) (lf 14966988999) (lf 14966988999)) (node (lf 140203773485231) (lf 882796795557085222) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525670533) (lf 954848888547205148) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 9371765730346996776988) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 137998239465486) (lf 48934106488855) (lf 48934106488855)) (node (lf 113039213249465437307715638) (lf 7231790286609372577804) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 8191210140077751713934) (lf 1144021519413788718) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091053) (lf 9298167906335885885470) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 936839992360697894) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 6051207677487115059220) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 7231952429390097743908) (lf 2483134469)) (node (lf 103915728511141) (lf 1144052852273938499) (lf 103915728511141) (lf 103915728511141)) (node (lf 12101532530700077023300) (lf 9298122882434240004148) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 6912794663) (lf 792710509358350348) (lf 6912794663) (lf 6912794663))) (node (node (lf 918820095354028164) (lf 3244417) (lf 9076861034940148318264) (lf 918820095354028164)) (node (lf 8929043885775664726162) (lf 1144026463994478608) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448841) (lf 101165472743480) (lf 5436448841) (lf 5436448841)) (node (lf 7449747505) (lf 1098975075229401136) (lf 7449747505) (lf 7449747505))) (node (node (lf 47832447049751) (lf 878300893987373086) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 8265105201110486532124) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553951382) (lf 1130504671472320532) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577896681) (lf 8560027917512914272268) (lf 16577896681) (lf 16577896681))) (node (node (lf 6778429477) (lf 900819991971561526) (lf 6778429477) (lf 6778429477)) (node (lf 12819226783) (lf 7822320301741961707564) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 1130512369932877872) (lf 6376054815) (lf 6376054815)) (node (lf 3408153) (lf 6494001592850987663380) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543626759) (lf 3408215) (lf 8560181053094384680996) (lf 1543626759)) (node (lf 61026184060967) (lf 819741997224149008) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044949476249731208) (lf 9298122883533751631926) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1925227) (lf 828743704423890964) (lf 1925227) (lf 1925227))) (node (node (lf 11745222791) (lf 112163272884240) (lf 1108015258624950360) (lf 11745222791)) (node (lf 134702591025331) (lf 7822131141761518780444) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839167571) (lf 134150821576820) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 1071964472581406788) (lf 16577880243) (lf 16577880243))) (node (node (lf 5973155863) (lf 1134996726899245086) (lf 5973155863) (lf 5973155863)) (node (lf 94905178124558540946620442) (lf 9297942726354516951070) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761939) (lf 828747553654112278) (lf 761939) (lf 761939)) (node (lf 2072701) (lf 882782498684698636) (lf 2072701) (lf 2072701))) (node (node (lf 127005875364007) (lf 1144014369366499382) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 9372080991117006307372) (lf 1728707) (lf 1728707)) (node (lf 12986944728738600517712) (lf 101165472350264) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309861) (lf 8560226080294565445652) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9195012228) (lf 3440993) (lf 8707655927592038826022) (lf 9195012228)) (node (lf 131403519221903) (lf 1144008871808172048) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947084) (lf 7896161338824648720460) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 1062931984559210518) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161191059) (lf 734173611149213724) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 7822203199355556839452) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 1130517865075179532) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443547861) (lf 127552476479576) (lf 16443547861) (lf 16443547861))) (node (node (lf 10478164980977407000588) (lf 1135001675037114412) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150015983770) (lf 7527172388865490616350) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 828752501791981604) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 675618015336906766) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7046897713) (lf 963882483530252364) (lf 7046897713) (lf 7046897713)) (node (lf 125907840311429) (lf 8265060175009817395246) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990887) (lf 1130534361507938372) (lf 1990887) (lf 1990887)) (node (lf 3506479) (lf 6789149499130388987926) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 7305658340891777351716) (lf 1138823)) (node (lf 59926403915789) (lf 1135024762163740739) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 8265042163909842763828) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 138004547862616) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143965709) (lf 3187075) (lf 1044931877553242160) (lf 42333143965709)) (node (lf 401453) (lf 1008906378532012048) (lf 401453) (lf 401453)) (node (lf 16040730767) (lf 137998105640972) (lf 16040730767) (lf 16040730767)) (node (lf 16040911023) (lf 1044926382142717990) (lf 16040911023) (lf 16040911023))) (node (node (lf 954848892909928580) (lf 1008892084880957468) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968418983) (lf 8265042150715703230492) (lf 135801968418983) (lf 135801968418983)) (node (lf 103366625961301253300994070) (lf 1071941932995690510) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114783975) (lf 6051207673089068548108) (lf 17114783975) (lf 17114783975))) (node (node (lf 1843357) (lf 918833290969448500) (lf 1843357) (lf 1843357)) (node (lf 4228309023) (lf 9371729710346070769708) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 1130531060959739942) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 7674521155976508391444) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 8560118002699601379364) (lf 9463472261)) (node (lf 130304007577741) (lf 810733698323546128) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514274869385) (lf 7527172402059630149686) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 936825697434468364) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828892453707908) (lf 86865915133968) (lf 1107993268392230980) (lf 918828892453707908)) (node (lf 29140480991253) (lf 1144030862041055248) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436448785) (lf 108862054137926) (lf 5436448785) (lf 5436448785)) (node (lf 893009) (lf 936849886690279480) (lf 893009) (lf 893009))) (node (node (lf 100615985488007) (lf 900806791725080606) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639157) (lf 9371954881531346681884) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348821) (lf 137998642118676) (lf 53332287348821) (lf 53332287348821)) (node (lf 16510779624) (lf 9076536751577721241612) (lf 16510779624) (lf 16510779624))) (node (node (lf 125905692565637) (lf 954863187500105782) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564849) (lf 7896125292435443646508) (lf 1564849) (lf 1564849)) (node (lf 17114603743) (lf 1044931880975925296) (lf 17114603743) (lf 17114603743)) (node (lf 3375389) (lf 792714904183635988) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3539287) (lf 9002947946860493013028) (lf 4765048839)) (node (lf 61026049777679) (lf 963857187447488528) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 9372080996614564446262) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 1044916486538067988) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898509) (lf 117658683621392) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973625493) (lf 9371657643955939688476) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 698136016963354636) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 108860778676294) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1261056277933637652) (lf 1144001175226966046) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1548443) (lf 7822230222052832739358) (lf 1548443) (lf 1548443)) (node (lf 680011) (lf 1130517865746268182) (lf 680011) (lf 680011)) (node (lf 1139548161054703836) (lf 1062926485121859596) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1035923583015338118) (lf 954873077803057219) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926090784102505085681668) (lf 9297969756748374245422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 1130533261190987832) (lf 843877) (lf 843877)) (node (lf 3424553) (lf 6125057705276382412822) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13422895238) (lf 3162467) (lf 828753596807315494) (lf 13422895238)) (node (lf 131404458746023) (lf 963865983540641808) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724033677) (lf 8265105227498765598796) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127393965) (lf 792723703497883684) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7748434236364146507923) (lf 783715955829489692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 9371729701549977747484) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330671253) (lf 1062934733606715404) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461493) (lf 135249057988696) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537312397) (lf 810743601377476654) (lf 10537312397) (lf 10537312397)) (node (lf 8389107765) (lf 9371846796239801221150) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 1130512369127571492) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024097) (lf 6789140487533087719438) (lf 1024097) (lf 1024097))) (node (node (lf 1400875) (lf 1135019264605519939) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 8265096203806836424750) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 1044943975603830854) (lf 1925315) (lf 1925315)) (node (lf 3473717) (lf 8560081966206000955414) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 6789194542823244169252) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 1135030262339436640) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933703852103) (lf 8265060178308352278580) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369543845) (lf 1130534363923857512) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 8707746009480191049784) (lf 81000834017446539126980612)) (node (lf 11879694508) (lf 954873077803057168) (lf 11879694508) (lf 11879694508)) (node (lf 16040648847) (lf 85222218596374) (lf 16040648847) (lf 16040648847)) (node (lf 909421) (lf 828759097586679856) (lf 909421) (lf 909421))) (node (node (lf 954862087519248516) (lf 1144003926019784732) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 7010591510958326464662) (lf 7896125283639350624284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 738675560972320788) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 675616915825278988) (lf 16577781943) (lf 16577781943))) (node (node (lf 352291) (lf 963869282075697204) (lf 352291) (lf 352291)) (node (lf 8523341855) (lf 8264952087519248678956) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 1130534359494672422) (lf 14832738461) (lf 14832738461)) (node (lf 3375377) (lf 6789140490831622602772) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000375941) (lf 3244369) (lf 7305793448880598712356) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 954848888546885648) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035269) (lf 9371846809433940754486) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 792711608869978126) (lf 16577781959) (lf 16577781959))) (node (node (lf 81604190059559036492267526) (lf 98966985670672) (lf 9076843028238220197958) (lf 81604190059559036492267526)) (node (lf 64325255864341) (lf 1135030259721961488) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223377) (lf 10402988120) (lf 6510223377) (lf 6510223377)) (node (lf 860209) (lf 1071957875511640120) (lf 860209) (lf 860209))) (node (node (lf 819742003734659206) (lf 954849988058832926) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 499755) (lf 7527046288075924013086) (lf 499755) (lf 499755)) (node (lf 6510288983) (lf 1130533258775068692) (lf 6510288983) (lf 6510288983)) (node (lf 16510681272) (lf 792710506137124876) (lf 16510681272) (lf 16510681272))) (node (node (lf 1026915284114751620) (lf 963870381587324982) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 104466222612656) (lf 7896161321232462676012) (lf 104466222612656) (lf 104466222612656)) (node (lf 2089183) (lf 1071953478740197424) (lf 2089183) (lf 2089183)) (node (lf 3490077) (lf 7674674278363839266836) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 1071946878650351652) (lf 13355786375)) (node (lf 91277957943850287122169870) (lf 810742494416699408) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 7896161336625625464904) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1107966881321369620) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605750796) (lf 123151745310736) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702859460757) (lf 7527046286976412385308) (lf 134702859460757) (lf 134702859460757)) (node (lf 1744981) (lf 738675560435449868) (lf 1744981) (lf 1744981)) (node (lf 13724936101521842143284) (lf 1098987169857306694) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 253979) (lf 810742501865848876) (lf 253979) (lf 253979)) (node (lf 1564827) (lf 9371756724247253647390) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 1062934734277804054) (lf 1810635) (lf 1810635)) (node (lf 9335178535360133824700) (lf 5534689832924518449166) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3825524773) (lf 1135017070347386952) (lf 3825524773) (lf 3825524773)) (node (lf 117111747322053) (lf 8264961095818015064110) (lf 117111747322053) (lf 117111747322053)) (node (lf 942187) (lf 891820488761327684) (lf 942187) (lf 942187)) (node (lf 3391789) (lf 7305649325995941199894) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597722763) (lf 3285391) (lf 9002839861568947552294) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 819754091852234768) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132676) (lf 9371954907919625748556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930401964) (lf 936838891574001700) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 3557007381) (lf 819744752848519196) (lf 3557007381) (lf 3557007381)) (node (lf 93696104730989123407855654) (lf 9297969746852769595420) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364884) (lf 698140415144149006) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 1071986462813962348) (lf 2023543) (lf 2023543))) (node (node (lf 8117414155484147122316) (lf 954858789453594670) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548469) (lf 9371864810638310735902) (lf 1548469) (lf 1548469)) (node (lf 8389402717) (lf 1130537657895387172) (lf 8389402717) (lf 8389402717)) (node (lf 3195139) (lf 8560027918612425900046) (lf 3195139) (lf 3195139))) (node (node (lf 11745468587) (lf 1144026468625399884) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504451858498) (lf 9298122879135705120814) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 8929278100447367282850) (lf 1130534361642156102) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408183) (lf 7674674279463350894614) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 8560226081394077073430) (lf 90119)) (node (lf 8633859947400709554314) (lf 1135023662652096579) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430052551) (lf 7527091336166825705524) (lf 14430052551) (lf 14430052551)) (node (lf 7852564549) (lf 1130533262801600592) (lf 7852564549) (lf 7852564549))) (node (node (lf 15944059559947) (lf 3342709) (lf 828759094365454384) (lf 15944059559947)) (node (lf 3288719405) (lf 1008905279020367888) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898083468) (lf 9371954912317672259668) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 1098968478159634468) (lf 8523735087) (lf 8523735087))) (node (node (lf 117108525670547) (lf 918820090991370268) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 7896026204447548293148) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587159) (lf 891797947900542990) (lf 48934106587159) (lf 48934106587159)) (node (lf 13798732086116386258998) (lf 6051198665889813790732) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10551960982613777399822) (lf 1135002774548742190) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058205) (lf 8265105202209998159902) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 1130504672680280102) (lf 8389369933) (lf 8389369933)) (node (lf 3326211) (lf 6789149494732342476814) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 8560081973902582349860) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 1144037459110920259) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333745221) (lf 9298113875234985246772) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 639588122027474956) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835717) (lf 3441023) (lf 1044936275599753272) (lf 112711552835717)) (node (lf 16308936883) (lf 963882476215304208) (lf 16308936883) (lf 16308936883)) (node (lf 1071978771065127054) (lf 137999850471462) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7449944113) (lf 1044931879700856880) (lf 7449944113) (lf 7449944113))) (node (node (lf 3691241495) (lf 878297595452440606) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 8265096193911231774748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 1130500273425743892) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310323383) (lf 7231862344203410636812) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1466531) (lf 1144013272338382900) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 7896026213243641315372) (lf 12819292335) (lf 12819292335)) (node (lf 8523620447) (lf 882802294390292528) (lf 8523620447) (lf 8523620447)) (node (lf 3522833) (lf 8560027921910960783380) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3490133) (lf 9076680879959936892964) (lf 13221798021)) (node (lf 1433647) (lf 774706000279355408) (lf 1433647) (lf 1433647)) (node (lf 936859236700815496) (lf 8265096208204882935862) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638257865) (lf 738671711876317204) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671480971) (lf 109964249595920) (lf 9076861048134287851600) (lf 10671480971)) (node (lf 93091568025198314593337364) (lf 6715326497336932417564) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556937) (lf 138004548092012) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662547) (lf 107761267048516) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551422750854) (lf 1008895937332641822) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1007679) (lf 9371720695450234617886) (lf 1007679) (lf 1007679)) (node (lf 6510288969) (lf 1130494776001740822) (lf 6510288969) (lf 6510288969)) (node (lf 2089211) (lf 7674674273965792755724) (lf 2089211) (lf 2089211))) (node (node (lf 3691307015) (lf 1135007169977540662) (lf 3691307015) (lf 3691307015)) (node (lf 1614019) (lf 9371909854331165917228) (lf 1614019) (lf 1614019)) (node (lf 6510321753) (lf 1130511270958104632) (lf 6510321753) (lf 6510321753)) (node (lf 3473695) (lf 7674728321559367811092) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 7674638259462424887334) (lf 13355901063)) (node (lf 105015240155303) (lf 963864884028997648) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928551661581) (lf 9298167929425630068808) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824868412175078228012) (lf 936831194992607254) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 82814444134824463330082835) (lf 139648916504592) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002839869819446395028) (lf 9371720694350722990108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 891797947766325260) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549861) (lf 1071971069651173456) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269899) (lf 963864884029186092) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 8264961087021922041886) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 792723697592205339) (lf 2056415) (lf 2056415)) (node (lf 1148555360443678910) (lf 6124994650483552600078) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3825606693) (lf 954875284275494988) (lf 3825606693) (lf 3825606693)) (node (lf 125907571875973) (lf 9371846805035894243374) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876163) (lf 1130531062973005892) (lf 1876163) (lf 1876163)) (node (lf 3408175) (lf 8781388851895389683734) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 6494001601647080685604) (lf 1204357)) (node (lf 26941055082509) (lf 1144030866671910996) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503909063) (lf 7527172400960118521908) (lf 15503909063) (lf 15503909063)) (node (lf 15638241477) (lf 127553751547992) (lf 15638241477) (lf 15638241477))) (node (node (lf 15944059559941) (lf 3277175) (lf 9076626843361478115376) (lf 15944059559941)) (node (lf 401455) (lf 918834384642424848) (lf 401455) (lf 401455)) (node (lf 16040730823) (lf 9372081014206750490710) (lf 16040730823) (lf 16040730823)) (node (lf 16040943791) (lf 891803994811842598) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136348821) (lf 954870333855924252) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669479) (lf 7527172387765978988572) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 1044920335231418382) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783987) (lf 7674512144379207122956) (lf 17114783987) (lf 17114783987))) (node (node (lf 1302685) (lf 819754099167117364) (lf 1302685) (lf 1302685)) (node (lf 16980091037) (lf 9371954882630858309662) (lf 16980091037) (lf 16980091037)) (node (lf 15101305037) (lf 1130517866820010022) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 6124994653782087483412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 7305739405685070168100) (lf 4630618117)) (node (lf 97318390243469) (lf 1144052856904466556) (lf 97318390243469) (lf 97318390243469)) (node (lf 12101532535098593321028) (lf 9298167918430513791028) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16040927463) (lf 828739306377379852) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891447050372) (lf 89620666875920) (lf 9076689904751377694788) (lf 918828891447050372)) (node (lf 1482805) (lf 963886874261880848) (lf 1482805) (lf 1482805)) (node (lf 44535388905489) (lf 138001058431032) (lf 44535388905489) (lf 44535388905489)) (node (lf 893033) (lf 1107982274484158512) (lf 893033) (lf 893033))) (node (node (lf 100615985488019) (lf 819744752982736926) (lf 100615985488019) (lf 100615985488019)) (node (lf 466999) (lf 9298122869240100470812) (lf 466999) (lf 466999)) (node (lf 1108003719927611542) (lf 891797948303196180) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577896633) (lf 8707601870102859120652) (lf 16577896633) (lf 16577896633))) (node (node (lf 88255274414894044026257412) (lf 918834390481076278) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 9298059827641410191404) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 936845489918836784) (lf 8523603999) (lf 8523603999)) (node (lf 3424537) (lf 6789149498030877360148) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 936838888352776228) (lf 2617368583)) (node (lf 61026184060943) (lf 900806791724777488) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663051) (lf 9371909859828724056118) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 891794099207192596) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745353871) (lf 116559171977232) (lf 9076861061328427384936) (lf 11745353871)) (node (lf 99517816152213) (lf 7895918118056491204636) (lf 99517816152213) (lf 99517816152213)) (node (lf 7718232147) (lf 138005084962932) (lf 7718232147) (lf 7718232147)) (node (lf 16309182643) (lf 1098986070345678916) (lf 16309182643) (lf 16309182643))) (node (node (lf 5973155861) (lf 1134993975838007326) (lf 5973155861) (lf 5973155861)) (node (lf 1564861) (lf 6715425577628246376478) (lf 1564861) (lf 1564861)) (node (lf 1007709) (lf 1130504671606538262) (lf 1007709) (lf 1007709)) (node (lf 8389566573) (lf 936825694213242892) (lf 8389566573) (lf 8389566573))) (node (node (lf 127005338427527) (lf 918844286085726280) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613893) (lf 7379508373079091216430) (lf 1613893) (lf 1613893)) (node (lf 15101321425) (lf 1044936279022436408) (lf 15101321425) (lf 15101321425)) (node (lf 3309863) (lf 8707800032884510294036) (lf 3309863) (lf 3309863)))) (node (node (node (lf 109960357789828) (lf 3473761) (lf 9076590809066900946982) (lf 109960357789828)) (node (lf 96218744414351) (lf 810743593928343568) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939107644646129676) (lf 8265096220299510841420) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590605) (lf 1071939183813967894) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013723795) (lf 711654507528044572) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 7895990175650529263644) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319301) (lf 85221547114508) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443547829) (lf 129751499767896) (lf 16443547829) (lf 16443547829))) (node (node (lf 10478164998020038606868) (lf 1144008874291871788) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548349) (lf 7822320294045380313118) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 1130504672546062372) (lf 1728667) (lf 1728667)) (node (lf 1040509) (lf 8707538820807587446798) (lf 1040509) (lf 1040509))) (node (node (lf 1333096279248781348) (lf 1008918473160097859) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 125908377182341) (lf 9298077843139431333934) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892547) (lf 1130537660042870852) (lf 1892547) (lf 1892547)) (node (lf 3375413) (lf 6789194535126662774806) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 7674593222366639472676) (lf 1204359)) (node (lf 90671650296583557193433100) (lf 1135024766928781398) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120453701) (lf 9298059832039456702516) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 138004682096728) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217707533) (lf 3219847) (lf 1098975073886994480) (lf 42334217707533)) (node (lf 3288702993) (lf 1135007169977434128) (lf 3288702993) (lf 3288702993)) (node (lf 13624729743) (lf 85221681725454) (lf 13624729743) (lf 13624729743)) (node (lf 17114718383) (lf 1062940780652232742) (lf 17114718383) (lf 17114718383))) (node (node (lf 954862087519248530) (lf 1134996726765027356) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135801968418967) (lf 9298059818845317169180) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151126) (lf 1130534357884059662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783959) (lf 6493929530858903093260) (lf 17114783959) (lf 17114783959))) (node (node (lf 15033680028) (lf 954862087988478004) (lf 15033680028) (lf 15033680028)) (node (lf 8523341879) (lf 7379508371979579588652) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 1062940781927301158) (lf 16980353237) (lf 16980353237)) (node (lf 3162383) (lf 675621313871790100) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000343173) (lf 3539277) (lf 8707691955289546227748) (lf 10000343173)) (node (lf 130304812884133) (lf 819740897712504848) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035271) (lf 7896107283534492270646) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 76974941470732) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 94568939094032) (lf 9076843027138708570180) (lf 1171471)) (node (lf 64324987412517) (lf 1008923970718318608) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223433) (lf 138001997955142) (lf 6510223433) (lf 6510223433)) (node (lf 892977) (lf 101164197281848) (lf 892977) (lf 892977))) (node (node (lf 118208171532423) (lf 918823944785068062) (lf 118208171532423) (lf 118208171532423)) (node (lf 1515703) (lf 9372080982320913285148) (lf 1515703) (lf 1515703)) (node (lf 48934106603593) (lf 1044920335634071572) (lf 48934106603593) (lf 48934106603593)) (node (lf 135256306679992) (lf 8707610877302113878028) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 125906229436549) (lf 954863182198366262) (lf 125906229436549) (lf 125906229436549)) (node (lf 1548473) (lf 8265060173910305767468) (lf 1548473) (lf 1548473)) (node (lf 1827031) (lf 1130531061630828592) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 8560081965106489327636) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3178841) (lf 9076734923155465437220) (lf 9597689991)) (node (lf 91276186993368266130636814) (lf 1008893184392282128) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1925323) (lf 7822338331533634011208) (lf 1925323) (lf 1925323)) (node (lf 16040943819) (lf 1062930885047582740) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398543) (lf 117653516083216) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702591025317) (lf 6641602571436743295004) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 698139315498287116) (lf 16309215443) (lf 16309215443)) (node (lf 13724936101522781798484) (lf 1044943974328762438) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 153937533927446) (lf 1144021518340046878) (lf 153937533927446) (lf 153937533927446)) (node (lf 2056381) (lf 7896017198347805163550) (lf 2056381) (lf 2056381)) (node (lf 104576584825608356753915930) (lf 85222218203158) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1139548161054703804) (lf 8707908114877520871436) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1035927981061849222) (lf 954873085252239432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681079912863791333380) (lf 9371756733043346669614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 1130534360702631992) (lf 942181) (lf 942181)) (node (lf 3457321) (lf 6493992586751244533782) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13422895236) (lf 3309923) (lf 8560118003799113007142) (lf 13422895236)) (node (lf 131403384938639) (lf 1008901980485435408) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301325) (lf 9298122895628379537484) (lf 121510062301325) (lf 121510062301325)) (node (lf 1135037413930598604) (lf 828752500516913188) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1220629) (lf 783712101566103580) (lf 1220629) (lf 1220629)) (node (lf 65424633258023) (lf 7379508363183486566428) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470204565) (lf 1130533258238197772) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664330421) (lf 1062977064535949416) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12684861589) (lf 819750800632234030) (lf 12684861589) (lf 12684861589)) (node (lf 4094009373) (lf 7822338308443889827870) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 90170356072484) (lf 1810525) (lf 1810525)) (node (lf 211114689265760) (lf 7231862345302922264590) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 3154485291) (lf 1135019269370642508) (lf 3154485291) (lf 3154485291)) (node (lf 8412670170696942895236) (lf 9298113871936450363438) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 1130531063107223622) (lf 1925283) (lf 1925283)) (node (lf 3506485) (lf 8707655918795945803798) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335435) (lf 3162439) (lf 7231916400593078714404) (lf 1335435)) (node (lf 90673421238057828838834188) (lf 1135030259721961539) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874311) (lf 9298077846437966217268) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041038983332) (lf 1130534364192292972) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293049483) (lf 3539325) (lf 8781532985775163473976) (lf 95118293049483)) (node (lf 1466419) (lf 1008916274136809488) (lf 1466419) (lf 1466419)) (node (lf 1071978771065159878) (lf 137998776729622) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7449976913) (lf 882802293115224112) (lf 7449976913) (lf 7449976913))) (node (node (lf 1237015) (lf 1144000075715338268) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 8265060165114212745244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 1130493676355878932) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 8707538819708075819020) (lf 16577650871) (lf 16577650871))) (node (node (lf 417827) (lf 1008905283517022260) (lf 417827) (lf 417827)) (node (lf 1564855) (lf 9297969755648862617644) (lf 1564855) (lf 1564855)) (node (lf 16980353181) (lf 1130537658029604902) (lf 16980353181) (lf 16980353181)) (node (lf 3408145) (lf 7231862348601457147924) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 7674728330355460833316) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 963856087935844368) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455598217) (lf 7896125297933001785398) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 828740405889007630) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961376916589078724614) (lf 107214463729680) (lf 9076861042636729712710) (lf 9961376916589078724614)) (node (lf 33538661720085) (lf 1144037459110920208) (lf 33538661720085) (lf 33538661720085)) (node (lf 12396644407632368042000) (lf 16845439064) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7047094321) (lf 1098979473275912248) (lf 7047094321) (lf 7047094321))) (node (node (lf 963857191810515078) (lf 954870333990141982) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1007677) (lf 7822194193255813709854) (lf 1007677) (lf 1007677)) (node (lf 5973401673) (lf 1130534358286712852) (lf 5973401673) (lf 5973401673)) (node (lf 16376463544) (lf 8560081960708442816524) (lf 16376463544) (lf 16376463544))) (node (node (lf 1026919682161262724) (lf 963877534855512118) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 565315) (lf 8265096202707324796972) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 1130534360165761072) (lf 1826975) (lf 1826975)) (node (lf 3522845) (lf 8560117993903508357140) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 1107975676206186532) (lf 10134610055)) (node (lf 91277957943850287122137102) (lf 819749693805658128) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 42336231399437) (lf 9298113886230101524552) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501005) (lf 792716006916489238) (lf 8389501005) (lf 8389501005))) (node (node (lf 1225023082331250702) (lf 123158389325840) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 134702322458773) (lf 7822194192156302082076) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610181) (lf 747682759690207244) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980549875) (lf 1107994369112064070) (lf 16980549875) (lf 16980549875))) (node (node (lf 221203) (lf 819749701120606252) (lf 221203) (lf 221203)) (node (lf 2056383) (lf 7379517371482252951582) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 1130533258909286422) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 6051198666989325418510) (lf 2089087) (lf 2089087))) (node (node (lf 7046750245) (lf 1144024264971190339) (lf 7046750245) (lf 7046750245)) (node (lf 125907840344261) (lf 9297978763947629002798) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 1130512371275055172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440941) (lf 7674584207470803320854) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11476770955) (lf 3482023) (lf 1044926379995103270) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 900818886352863248) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8117504253868195217548) (lf 9372081008709192351820) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 90169081004068) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5704491029) (lf 819740898585133084) (lf 5704491029) (lf 5704491029)) (node (lf 93696104730989123407855638) (lf 9371756723147742019612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098995421161226388) (lf 738675560569667598) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975260759) (lf 1108015259832991852) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1302559) (lf 963865983540813870) (lf 1302559) (lf 1302559)) (node (lf 1548461) (lf 7896161313535881281566) (lf 1548461) (lf 1548461)) (node (lf 6510321693) (lf 792724797103849499) (lf 6510321693) (lf 6510321693)) (node (lf 3219847) (lf 8781388847497343172622) (lf 3219847) (lf 3219847))) (node (node (lf 11611234443) (lf 963886874261880899) (lf 11611234443) (lf 11611234443)) (node (lf 12027664485213765386246) (lf 9371909855430677545006) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876069) (lf 138002668650576) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 8560117995003019984918) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 8707800033984021921814) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 1135023667417153620) (lf 1417261) (lf 1417261)) (node (lf 15503794375) (lf 8264961099116549947444) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 1130534362313244752) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740152582155) (lf 3162487) (lf 8560118009296671146032) (lf 24740152582155)) (node (lf 26941189365777) (lf 1135006070465789968) (lf 26941189365777) (lf 26941189365777)) (node (lf 14027415751) (lf 9372081013107238862932) (lf 14027415751) (lf 14027415751)) (node (lf 13503584176538450182190) (lf 792724803009511462) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 117110136283283) (lf 918841536836894748) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669491) (lf 8264961085922410414108) (lf 135802102669491) (lf 135802102669491)) (node (lf 52232775720983) (lf 1130512367651176462) (lf 52232775720983) (lf 52232775720983)) (node (lf 13798700558169410289718) (lf 6493920523659648335884) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10671546511) (lf 1135002771931029550) (lf 10671546511) (lf 10671546511)) (node (lf 16980091061) (lf 9298122870339612098590) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1130511269750145062) (lf 6241755165) (lf 6241755165)) (node (lf 3449251) (lf 6789194530728616263694) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3342663) (lf 8707655926492527198244) (lf 1089541)) (node (lf 130303739125925) (lf 1144037463741677664) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333810761) (lf 9371900851529957670964) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 666609719791747084) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552966797) (lf 3506559) (lf 1071957873766629432) (lf 112711552966797)) (node (lf 12282388627) (lf 1008918473160097808) (lf 12282388627) (lf 12282388627)) (node (lf 1071978770662473870) (lf 96767426232368) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 909393) (lf 1062946278210371632) (lf 909393) (lf 909393))) (node (node (lf 5838725143) (lf 810737553727979550) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 9298113862040845713436) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951430) (lf 828747553519894548) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310192311) (lf 7305649320498383061004) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1351717) (lf 1144013269854871604) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 8264961094718503436332) (lf 12819292319) (lf 12819292319)) (node (lf 6510338079) (lf 1130511270421233712) (lf 6510338079) (lf 6510338079)) (node (lf 3391763) (lf 9002749779680795328532) (lf 3391763) (lf 3391763)))) (node (node (node (lf 7231862348606289805445) (lf 3539285) (lf 7674737337554715590692) (lf 7231862348606289805445)) (node (lf 26941189349415) (lf 783713199668314128) (lf 26941189349415) (lf 26941189349415)) (node (lf 1044945627757707400) (lf 9298113876334496874550) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638241481) (lf 747678911131074580) (lf 15638241481) (lf 15638241481))) (node (node (lf 11745222795) (lf 112155286593552) (lf 1062977062656868440) (lf 11745222795)) (node (lf 93091568025196665124454420) (lf 7379409283991684235292) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123159329734856) (lf 130852286693486) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662515) (lf 1044942874817134660) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825393685) (lf 1008893184392585246) (lf 3825393685) (lf 3825393685)) (node (lf 417835) (lf 7895990176750040891422) (lf 417835) (lf 417835)) (node (lf 12691792317210438565960) (lf 792718756635082774) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056435) (lf 828739303156154380) (lf 2056435) (lf 2056435))) (node (node (lf 88859811120685952352403462) (lf 1135014320695902262) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 9298167914032467279916) (lf 1630403) (lf 1630403)) (node (lf 6510321745) (lf 936849887965347896) (lf 6510321745) (lf 6510321745)) (node (lf 3490079) (lf 882786896731209748) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 792724799788285990) (lf 13356032135)) (node (lf 97318524477583) (lf 1008900880973791248) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947140) (lf 9371954905720602493000) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639757) (lf 82472499609622) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10134659219) (lf 139646432993296) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 7379481341585722294300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762089264516544363790356) (lf 1130512367516958732) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980549845) (lf 1098992667415445584) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286173) (lf 1008900885470511148) (lf 1286173) (lf 1286173)) (node (lf 2056363) (lf 9297978755151535980574) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 792723704772952100) (lf 1826971) (lf 1826971)) (node (lf 1148555360443547838) (lf 6493929531958414721038) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7046832165) (lf 963882476215304227) (lf 7046832165) (lf 7046832165)) (node (lf 125908377247941) (lf 7822338317239982850094) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 1062957274601717828) (lf 1876131) (lf 1876131)) (node (lf 3440943) (lf 9002749780780306956310) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 6789149506826970382372) (lf 1335429)) (node (lf 59926672416805) (lf 1008923970718318659) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430036103) (lf 7822320306140008218676) (lf 14430036103) (lf 14430036103)) (node (lf 15638241445) (lf 138004279394392) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740152582149) (lf 3309943) (lf 882802289893998640) (lf 24740152582149)) (node (lf 3288719377) (lf 954863182198259728) (lf 3288719377) (lf 3288719377)) (node (lf 14027382927) (lf 9372081019704308629600) (lf 14027382927) (lf 14027382927)) (node (lf 17114718439) (lf 936839991085629478) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136283269) (lf 963856087936163868) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669463) (lf 7822320292945868685340) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 1062934733740933134) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880279) (lf 666609716570521612) (lf 16577880279) (lf 16577880279))) (node (node (lf 15100797085) (lf 900818892459933748) (lf 15100797085) (lf 15100797085)) (node (lf 1564735) (lf 9372080983420424912926) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 91269867700262) (lf 16980386013) (lf 16980386013)) (node (lf 3178765) (lf 6493929535256949604372) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 7674674287159932289060) (lf 4630683653)) (node (lf 130304007577765) (lf 711654505045000208) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614661) (lf 9371954894725486215220) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 882782501905924108) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828892453707914) (lf 85766403489808) (lf 936856480538820676) (lf 918828892453707914)) (node (lf 31339638579237) (lf 1008922871206674448) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223437) (lf 107762542510148) (lf 6510223437) (lf 6510223437)) (node (lf 7315726417) (lf 882806691161735224) (lf 7315726417) (lf 7315726417))) (node (node (lf 118208171532435) (lf 819741998096760862) (lf 118208171532435) (lf 118208171532435)) (node (lf 466997) (lf 9371909845535072895004) (lf 466997) (lf 466997)) (node (lf 1108007568553853078) (lf 1130517865612050452) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577798329) (lf 8781388846397831544844) (lf 16577798329) (lf 16577798329))) (node (node (lf 99517413499013) (lf 918834384642531382) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325151) (lf 9371846803936382615596) (lf 17114325151) (lf 17114325151)) (node (lf 15101321431) (lf 1130517867491098672) (lf 15101321431) (lf 15101321431)) (node (lf 3473689) (lf 6789194534027151147028) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764852231) (lf 3473751) (lf 8560226089090658467876) (lf 4764852231)) (node (lf 61026049810471) (lf 918821190502694928) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679563) (lf 9298167919530025418806) (lf 1679563) (lf 1679563)) (node (lf 16040960235) (lf 936830095480979476) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 116553870237712) (lf 9076870070726705397868) (lf 783713206178758790)) (node (lf 134702322573477) (lf 8264852999531353325596) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430150867) (lf 135250333204598) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056519836713138) (lf 1107993269600436292) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 153935386165268) (lf 1135014319085289502) (lf 153935386165268) (lf 153935386165268)) (node (lf 1548467) (lf 7379508364282998194206) (lf 1548467) (lf 1548467)) (node (lf 778323) (lf 882790749182656534) (lf 778323) (lf 778323)) (node (lf 114852565098911132447113276) (lf 8707800028486463782924) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 819750800901554310) (lf 918844280247222339) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 46734412161093) (lf 7527082325669036064814) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305041) (lf 1130531062167699512) (lf 15101305041) (lf 15101305041)) (node (lf 3326247) (lf 8707908119275567382548) (lf 3326247) (lf 3326247)))) (node (node (node (lf 109960357789828) (lf 3514795) (lf 7231952430489609371686) (lf 109960357789828)) (node (lf 131403384971431) (lf 819750793317302288) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082885) (lf 9298113888429124780108) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590573) (lf 1107967980832997398) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161207443) (lf 774708756574732316) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 8264925057125391384604) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112149942421) (lf 1044920335097200652) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443416757) (lf 130851011412056) (lf 16443416757) (lf 16443416757))) (node (node (lf 10478164998020038606860) (lf 1144008871808360492) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074925) (lf 7896107270340352737310) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 882795697320525860) (lf 2056395) (lf 2056395)) (node (lf 8523849825) (lf 6125057700878335901710) (lf 8523849825) (lf 8523849825))) (node (node (lf 1333122668064800806) (lf 1008918479804039244) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 8412670172896167502018) (lf 9371864819434403758126) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892515) (lf 1130517868967493702) (lf 1892515) (lf 1892515)) (node (lf 3391797) (lf 7674638250666331865110) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 747687704002871332) (lf 1335431)) (node (lf 90673421238059478307651620) (lf 1144031961552699459) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166964805) (lf 9371846808334429126708) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 1062977065811017832) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217805837) (lf 3391869) (lf 9076861030542101807152) (lf 42334217805837)) (node (lf 401425) (lf 1144014369366392848) (lf 401425) (lf 401425)) (node (lf 16040681615) (lf 85222084378644) (lf 16040681615) (lf 16040681615)) (node (lf 1144045712696983726) (lf 1071947979906990118) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 954862087049461892) (lf 1134992876326379548) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642742935) (lf 9371846795140289593372) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511405016791359471638) (lf 698140415546802196) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783927) (lf 6789077436038792790028) (lf 17114783927) (lf 17114783927))) (node (node (lf 303139) (lf 954870335466537012) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 7527082324569524437036) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 1130533259983028262) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 6125057704176870785044) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074084997) (lf 3178833) (lf 8781478931584518651940) (lf 11074084997)) (node (lf 130303739076749) (lf 900805692213133328) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614601) (lf 8265042165009354391606) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 1062926487001071628) (lf 16040911047) (lf 16040911047))) (node (node (lf 25839664226311) (lf 107213926793232) (lf 9076861041537218084932) (lf 25839664226311)) (node (lf 31339638464533) (lf 1135024762163740688) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750363153) (lf 114359612276816) (lf 53331750363153) (lf 53331750363153)) (node (lf 7315529777) (lf 1044936277747367992) (lf 7315529777) (lf 7315529777))) (node (node (lf 118209782210711) (lf 918821190502998046) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515701) (lf 6641602572536254922782) (lf 1515701) (lf 1515701)) (node (lf 5973401685) (lf 1130531059751780372) (lf 5973401685) (lf 5973401685)) (node (lf 16510779576) (lf 6789194529629104635916) (lf 16510779576) (lf 16510779576))) (node (node (lf 810742502000967812) (lf 954870335600754742) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1548465) (lf 9298077842039919706156) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 1062946279485440048) (lf 17114587351) (lf 17114587351)) (node (lf 3440925) (lf 9002803822876323872788) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3211609) (lf 1044925280483475492) (lf 10134560903)) (node (lf 91277957943850287122169894) (lf 1134993975837704208) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663115) (lf 9298077857433082495048) (lf 1663115) (lf 1663115)) (node (lf 16040943787) (lf 1071938084302340116) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398541) (lf 117660831105040) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702591025301) (lf 6715389547731715719196) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 666609718919331852) (lf 14430134419) (lf 14430134419)) (node (lf 13724936101522781667380) (lf 1062958372838277190) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 153937533927444) (lf 783720904101576748) (lf 153937533927444) (lf 153937533927444)) (node (lf 1564851) (lf 8264952079822667284510) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 1044920335768289302) (lf 1827037) (lf 1827037)) (node (lf 1139548161054572732) (lf 8781713105571002810380) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8486322024707295297670) (lf 963880277192015939) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 7379517380278345973806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 1130537659237564472) (lf 942183) (lf 942183)) (node (lf 3244331) (lf 6789140491931134230550) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1138699) (lf 3244397) (lf 8707691956389057855526) (lf 1138699)) (node (lf 7010555477762724118670) (lf 1135002771930857488) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323533) (lf 9371909871923351961676) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930598572) (lf 882795696045457444) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1946329107) (lf 810737553593761820) (lf 1946329107) (lf 1946329107)) (node (lf 65424633159703) (lf 7527082315773431414812) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364932) (lf 1071941932861472780) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134705544077493) (lf 1099005861554978920) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14832345237) (lf 878301994572759086) (lf 14832345237) (lf 14832345237)) (node (lf 8389107757) (lf 7896125284738862252062) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 1044925283906158628) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 7305649321597894688782) (lf 3162371) (lf 3162371))) (node (node (lf 7181033515) (lf 1144026466477916236) (lf 7181033515) (lf 7181033515)) (node (lf 8412670172895966150788) (lf 9371900848231422787630) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 1062958374113345606) (lf 1990851) (lf 1990851)) (node (lf 3522869) (lf 9076590800270807924758) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597579) (lf 3211591) (lf 7305703376888051138596) (lf 1597579)) (node (lf 90673421238059478307602444) (lf 1135030264486920288) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57730333745223) (lf 9371864822732938641460) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986815079) (lf 1099008061853302892) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552835723) (lf 3359103) (lf 936849883469054008) (lf 112711552835723)) (node (lf 3691421747) (lf 1135017065582231568) (lf 3691421747) (lf 3691421747)) (node (lf 999913480043151502) (lf 90170356465700) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7449976881) (lf 891809492369981488) (lf 7449976881) (lf 7449976881))) (node (node (lf 2080563219) (lf 1144021518205829148) (lf 2080563219) (lf 2080563219)) (node (lf 9076653869361651925142) (lf 9298077833243826683932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 747682760227078164) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421719) (lf 6125057699778824273932) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1351843) (lf 1008913530995081268) (lf 1351843) (lf 1351843)) (node (lf 1564847) (lf 9371756731943835041836) (lf 1564847) (lf 1564847)) (node (lf 9298167940976408625308) (lf 828759092217905179) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3440913) (lf 7305649324896429572116) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 882795692824231972) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 1008892084880637968) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595131529) (lf 8265060179407863906358) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 936826796946096142) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961448974183116652550) (lf 100066497314832) (lf 1044949469739286608) (lf 9961448974183116652550)) (node (lf 64324987297813) (lf 1144052852273938448) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432137) (lf 127553751810152) (lf 14027432137) (lf 14027432137)) (node (lf 663601) (lf 1107986672530669624) (lf 663601) (lf 663601))) (node (node (lf 963870386419851410) (lf 963859941058854942) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516147) (lf 7895981169550786134046) (lf 516147) (lf 516147)) (node (lf 53332287332425) (lf 1130537656821645332) (lf 53332287332425) (lf 53332287332425)) (node (lf 1024123) (lf 8707655913298387664908) (lf 1024123) (lf 1024123))) (node (node (lf 8412526040113556504708) (lf 1008906383028650038) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 9371900847131911159852) (lf 581699) (lf 581699)) (node (lf 17114587295) (lf 1098975076504469552) (lf 17114587295) (lf 17114587295)) (node (lf 3359007) (lf 8707691946493453205524) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 8781695104366632828964) (lf 11208351879)) (node (lf 97318524510375) (lf 900814488306286608) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928820162629) (lf 9371900862525073948744) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389500973) (lf 828744803935518742) (lf 8389500973) (lf 8389500973))) (node (node (lf 1225023082331250700) (lf 138549404860432) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 6936804533563976614036) (lf 7895981168451274506268) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 792718755963994124) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662549) (lf 114358336815184) (lf 16443662549) (lf 16443662549))) (node (node (lf 1286299) (lf 918828892922937388) (lf 1286299) (lf 1286299)) (node (lf 1466539) (lf 7527091324072197799966) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 1130534358420930582) (lf 1810587) (lf 1810587)) (node (lf 8523800687) (lf 6493920524759159963662) (lf 8523800687) (lf 8523800687))) (node (node (lf 3825606695) (lf 1144024269602144328) (lf 3825606695) (lf 3825606695)) (node (lf 112713432342661) (lf 7527172397661583638574) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 936856485035114564) (lf 1892581) (lf 1892581)) (node (lf 3457325) (lf 738672808166719510) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11476787339) (lf 3195253) (lf 9076861025044543668262) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 918833285130780688) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707800064226900869260) (lf 9298122900026426048596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413527748780) (lf 1044925282631090212) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5704687637) (lf 878301993364799516) (lf 5704687637) (lf 5704687637)) (node (lf 93696104703966975552176150) (lf 7379517370382741323804) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002017000365523092) (lf 1130493675953225742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975162455) (lf 1099009160089862254) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10551816850382935736334) (lf 963877534318641198) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548445) (lf 8265096195010743402526) (lf 1548445) (lf 1548445)) (node (lf 6241820749) (lf 792724804284579878) (lf 6241820749) (lf 6241820749)) (node (lf 3227907) (lf 9002749776382260445198) (lf 3227907) (lf 3227907))) (node (node (lf 15772000427) (lf 963886881576763476) (lf 15772000427) (lf 15772000427)) (node (lf 12027736542807803314182) (lf 9298167915131978907694) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 1044949473161969744) (lf 7852597349) (lf 7852597349)) (node (lf 3473719) (lf 8707691947592964833302) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 1106053) (lf 3440955) (lf 8707908120375079010326) (lf 1106053)) (node (lf 26941055131685) (lf 1144030864524427348) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512007) (lf 9297978767246163886132) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 1130537660848177232) (lf 15906709733) (lf 15906709733))) (node (node (lf 42332338626571) (lf 3228023) (lf 8707691961886615994416) (lf 42332338626571)) (node (lf 3288719405) (lf 1144013269854748688) (lf 3288719405) (lf 3288719405)) (node (lf 14027415695) (lf 9298167937122211463254) (lf 14027415695) (lf 14027415695)) (node (lf 17114718443) (lf 828753600028540966) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516339626117) (lf 954852741669879836) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091751) (lf 9297978754052024352796) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254343) (lf 85221681332238) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798732086115580952630) (lf 6789068428839538032652) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 14966579351) (lf 1144009973803499566) (lf 14966579351) (lf 14966579351)) (node (lf 12684992669) (lf 9371909846634584522782) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 1130512369261789222) (lf 8389369885) (lf 8389369885)) (node (lf 3482023) (lf 9076861011850404134926) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 9002803831672416895012) (lf 1409392645)) (node (lf 130303739125901) (lf 1144052854756982908) (lf 130303739125901) (lf 130303739125901)) (node (lf 12101460473106039095364) (lf 8265105214304626065460) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7986798631) (lf 675616919046504460) (lf 7986798631) (lf 7986798631))) (node (node (lf 774704907278172292) (lf 3178881) (lf 8707908139066776682552) (lf 774704907278172292)) (node (lf 16308953267) (lf 1135019264605519888) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 138000521560112) (lf 1712209) (lf 1712209)) (node (lf 909361) (lf 1071953477465129008) (lf 909361) (lf 909361))) (node (node (lf 5838921751) (lf 810734798842003486) (lf 5838921751) (lf 5838921751)) (node (lf 3825655861) (lf 9371900838335818137628) (lf 3825655861) (lf 3825655861)) (node (lf 999917328870719638) (lf 828743703551475732) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9372058511608756486326) (lf 738667310608580620) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3557138469) (lf 1144021519816441908) (lf 3557138469) (lf 3557138469)) (node (lf 17114325175) (lf 7527172396562072010796) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 891809493645049904) (lf 8523604055) (lf 8523604055)) (node (lf 3375385) (lf 9076536755975767752724) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3359063) (lf 891802892078989348) (lf 1105927)) (node (lf 26941189316623) (lf 810734797835190288) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044949476249747592) (lf 8265105215404137693238) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108541542600) (lf 792714907404861460) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10671480967) (lf 112155286855696) (lf 1108013059601662040) (lf 10671480967)) (node (lf 93091568025198314593222676) (lf 7526983236581629083676) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 138004682309742) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 1062957273326649412) (lf 16577880275) (lf 16577880275))) (node (node (lf 5972877333) (lf 1008913529518686238) (lf 5972877333) (lf 5972877333)) (node (lf 417819) (lf 8264925058224903012382) (lf 417819) (lf 417819)) (node (lf 778333) (lf 1130500273559961622) (lf 778333) (lf 778333)) (node (lf 2056427) (lf 8707691942095406694412) (lf 2056427) (lf 2056427))) (node (node (lf 100617059360903) (lf 1144014371850010678) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 9371954890327439704108) (lf 1663171) (lf 1663171)) (node (lf 6510288977) (lf 1130517868027969592) (lf 6510288977) (lf 6510288977)) (node (lf 3522847) (lf 936830092259754004) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 8560081975002093977638) (lf 7305658333200028598407)) (node (lf 131403519221927) (lf 1135001672419213328) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344237589254090412032012) (lf 9372081006510169096264) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639725) (lf 1044917586049695766) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013707411) (lf 139651063988240) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 7527055294175667142684) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632852) (lf 936833944040112140) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549813) (lf 1107999866670202960) (lf 16980549813) (lf 16980549813))) (node (node (lf 10478020865789331144716) (lf 1008913530458210348) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056347) (lf 9371765731446508404766) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 1130500274499485732) (lf 1728715) (lf 1728715)) (node (lf 1148555359906676926) (lf 6789077437138304417806) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7046897701) (lf 963882476215304259) (lf 7046897701) (lf 7046897701)) (node (lf 117111747289221) (lf 7896125293534955274286) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 1130533261996294212) (lf 1925351) (lf 1925351)) (node (lf 3457327) (lf 6494001593950499291158) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 7231871364596804927524) (lf 1597573)) (node (lf 59926672416781) (lf 1008923977362178134) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466154191170060422) (lf 7896107282434980642868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 129752774836312) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740957921293) (lf 3449251) (lf 936845485422542896) (lf 24740957921293)) (node (lf 3288702993) (lf 963870381587218448) (lf 3288702993) (lf 3288702993)) (node (lf 16040845521) (lf 85221547507724) (lf 16040845521) (lf 16040845521)) (node (lf 140203773452463) (lf 91268592631846) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 810733704834072708) (lf 963877533110681628) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 100617327796375) (lf 7896107269240841109532) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 1130533258372415502) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880247) (lf 8707529812508821061644) (lf 16577880247) (lf 16577880247))) (node (node (lf 1843359) (lf 900827139937992756) (lf 1843359) (lf 1843359)) (node (lf 4228309039) (lf 8264925065921484406828) (lf 4228309039) (lf 4228309039)) (node (lf 15101304989) (lf 1044926383417786406) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 6789077440436839301140) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3440973) (lf 828752497295687716) (lf 4630814725)) (node (lf 103915728511117) (lf 783712100156669968) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595147973) (lf 9372080995515052818484) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 891789701160681484) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046286980775231620) (lf 107212852920336) (lf 1062957271447437380) (lf 7527046286980775231620)) (node (lf 31339638579221) (lf 1135023662652096528) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395921) (lf 138001863737412) (lf 53331750395921) (lf 53331750395921)) (node (lf 7315726385) (lf 891813890416492600) (lf 7315726385) (lf 7315726385))) (node (node (lf 118209782145171) (lf 878301993499017246) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 9298167905236374257692) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 85222083985428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443580601) (lf 9002749775282748817420) (lf 16443580601) (lf 16443580601))) (node (node (lf 125906229502117) (lf 918841538581725238) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564857) (lf 7822338316140471222316) (lf 1564857) (lf 1564857)) (node (lf 1843423) (lf 96767425839152) (lf 1843423) (lf 1843423)) (node (lf 3490073) (lf 7674638249566820237332) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764917767) (lf 3490135) (lf 8781587017975575740452) (lf 4764917767)) (node (lf 61026049810447) (lf 954849988058529808) (lf 61026049810447) (lf 61026049810447)) (node (lf 15772262603) (lf 9371954895824997842998) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 81372987981844) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854093) (lf 116561319460880) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573461) (lf 9297870667660967264284) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309199059) (lf 138005219180662) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 936857583271673926) (lf 2007157) (lf 2007157))) (node (node (lf 153937533648916) (lf 1144003926154002462) (lf 153937533648916) (lf 153937533648916)) (node (lf 1548459) (lf 7527082316872943042590) (lf 1548459) (lf 1548459)) (node (lf 778315) (lf 1130511268676403222) (lf 778315) (lf 778315)) (node (lf 139104664527037) (lf 8781587004781436207116) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1035927981531652258) (lf 918844288233209928) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115943860034904130) (lf 8264952088618760306734) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123709958095056) (lf 1062950677531951160) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375401) (lf 9076861015148939018260) (lf 3375401) (lf 3375401)))) (node (node (node (lf 109960357789828) (lf 3539297) (lf 7674674288259443916838) (lf 109960357789828)) (node (lf 131403384971407) (lf 918829986595848208) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323589) (lf 9371900864724097204300) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 747687707224096804) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161436819) (lf 878296495806578716) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508519) (lf 9297942725255005323292) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206597) (lf 1130531059214909452) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461525) (lf 134149546344536) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85837127663780156267462668) (lf 1144021519279570988) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074909) (lf 9298059819944828796958) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 891802896575283236) (lf 1663131) (lf 1663131)) (node (lf 1040481) (lf 6493992582353198022670) (lf 1040481) (lf 1040481))) (node (node (lf 1333122668064800804) (lf 1135019267223158860) (lf 1333122668064800804) (lf 1333122668064800804)) (node (lf 7822338331541218279556) (lf 7896161322331974303790) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 108862053744710) (lf 1990891) (lf 1990891)) (node (lf 3424565) (lf 792716003695263766) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 8560036937906308562980) (lf 1597575)) (node (lf 90673421184014633310388236) (lf 1135030259721961507) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259987013) (lf 7822338320538517733428) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 1130533264412213352) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 7674728341350577111096) (lf 81000833945388945089052676)) (node (lf 11879702701) (lf 918844280247222288) (lf 11879702701) (lf 11879702701)) (node (lf 14966907023) (lf 137998642511892) (lf 14966907023) (lf 14966907023)) (node (lf 7449976937) (lf 1098969577671262246) (lf 7449976937) (lf 7449976937))) (node (node (lf 7822230220957683957892) (lf 1135014318951071772) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 7822338307344378200092) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215052822) (lf 1130485979774369812) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 7674521151578461880332) (lf 16577781975) (lf 16577781975))) (node (node (lf 319523) (lf 963869287243235380) (lf 319523) (lf 319523)) (node (lf 8523341871) (lf 7822230229749414133804) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 1071947981182058534) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 6493992585651732906004) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221568645) (lf 3211601) (lf 9076626836764408348708) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 918820090991050768) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147913) (lf 9298059833138968330294) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 1107962483274858508) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603766799) (lf 107214061027344) (lf 9076734941847163109446) (lf 25840603766799)) (node (lf 64325255864357) (lf 1144031961552699408) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436416017) (lf 138002669043792) (lf 5436416017) (lf 5436416017)) (node (lf 860241) (lf 1062950676256882744) (lf 860241) (lf 860241))) (node (node (lf 118209782145159) (lf 954852741804097566) (lf 118209782145159) (lf 118209782145159)) (node (lf 516157) (lf 7379472335485979164702) (lf 516157) (lf 516157)) (node (lf 53332287348809) (lf 1062934734143586324) (lf 53332287348809) (lf 53332287348809)) (node (lf 135256306679992) (lf 7674638245168773726220) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1026919682631049378) (lf 963870386754863158) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1515697) (lf 9371864818334892130348) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 1130533260654116912) (lf 14967038111) (lf 14967038111)) (node (lf 3473693) (lf 7231952420594004721684) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208302727) (lf 3277145) (lf 1062939679261392932) (lf 11208302727)) (node (lf 91277957880799342247591950) (lf 1144001175226662928) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15772246155) (lf 9371864833728054919240) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 1098959682066612244) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225005488064806924) (lf 123156241842192) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 103915996881045) (lf 7379472334386467536924) (lf 103915996881045) (lf 103915996881045)) (node (lf 8929188018558074372242) (lf 698140415009931276) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724904574675183108148) (lf 1071965572093034566) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 237595) (lf 878297596391964716) (lf 237595) (lf 237595)) (node (lf 1564843) (lf 9297969747952281223198) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 1130531059885998102) (lf 1810643) (lf 1810643)) (node (lf 1139548160517701820) (lf 9076861010750892507148) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3288653861) (lf 1135017065582231619) (lf 3288653861) (lf 3288653861)) (node (lf 97926681115943859833552900) (lf 7896026214343152943150) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843811) (lf 1130538758749208632) (lf 843811) (lf 843811)) (node (lf 3375405) (lf 7231862349700968775702) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1006739467) (lf 3244399) (lf 8781478932684030279718) (lf 1006739467)) (node (lf 8781505959783715651750) (lf 1144009971319816208) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 9298167931624653324364) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 891802895300214820) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1946329093) (lf 810733699330375708) (lf 1946329093) (lf 1946329093)) (node (lf 93694038668630720082395158) (lf 8264952078723155656732) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 990909030104334484) (lf 698139315632504846) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298262528114529304756) (lf 1108013060809736296) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14832345229) (lf 918829992434565166) (lf 14832345229) (lf 14832345229)) (node (lf 8389107741) (lf 9298077834343338311710) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 1062939682415673380) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 738668410120208398) (lf 3187075) (lf 3187075))) (node (node (lf 90068884478223274941366282) (lf 1144026463994478659) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630279) (lf 8265105211006091182126) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 1130533262130511942) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 7231952421693516349462) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335443) (lf 3227975) (lf 7674638258362913259556) (lf 1335443)) (node (lf 97318390292645) (lf 1144037459110920227) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933703852101) (lf 7896161325630509187124) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274567) (lf 1130537662727225452) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049477) (lf 3383707) (lf 8560226100085774745656) (lf 95118293049477)) (node (lf 12282405043) (lf 1144024264971190288) (lf 12282405043) (lf 12282405043)) (node (lf 1071971074081079438) (lf 137999716253732) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 909417) (lf 936845488643768368) (lf 909417) (lf 909417))) (node (node (lf 5838659603) (lf 774708756708950046) (lf 5838659603) (lf 5838659603)) (node (lf 9076626847213796245654) (lf 9371864809538799108124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 1130494775867523092) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310421687) (lf 6493992581253686394892) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1368227) (lf 1135006073083625524) (lf 1368227) (lf 1368227)) (node (lf 1564831) (lf 7379517379178834346028) (lf 1564831) (lf 1564831)) (node (lf 1826911) (lf 828759098861748272) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 7674584206371291693076) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 8560172045895129923620) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 1134992876326060048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 9298077847537477845046) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 78074453098510) (lf 1908841) (lf 1908841))) (node (node (lf 9961448981879765196810) (lf 100060054863888) (lf 1062963868517204048) (lf 9961448981879765196810)) (node (lf 93089501971846011145191444) (lf 6346391615862070296604) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206733) (lf 138004279656552) (lf 15101206733) (lf 15101206733)) (node (lf 7986913395) (lf 891820487486259268) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870385950048390) (lf 963857187447791646) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516139) (lf 8264916051025648255006) (lf 516139) (lf 516139)) (node (lf 6510288981) (lf 738675561106538518) (lf 6510288981) (lf 6510288981)) (node (lf 1040507) (lf 9002803818478277361676) (lf 1040507) (lf 1040507))) (node (node (lf 1368103) (lf 1008913531129298998) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 8265105209906579554348) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 1130537658700693552) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 8781478922788425629716) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3473755) (lf 9076861023945032040484) (lf 13355835527)) (node (lf 97318524510351) (lf 918828887084204048) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388872717) (lf 9298122893429356281928) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 882787999464062998) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 138546787147792) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 8264916049926136627228) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610133) (lf 1130500272888872972) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662517) (lf 1044949471886901328) (lf 16443662517) (lf 16443662517))) (node (node (lf 1302683) (lf 918841537910636588) (lf 1302683) (lf 1302683)) (node (lf 1466523) (lf 7822239229252087496734) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 1130537656955863062) (lf 1827027) (lf 1827027)) (node (lf 115457101795695841518534718) (lf 6789068429939049660430) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7046832167) (lf 954875282128011340) (lf 7046832167) (lf 7046832167)) (node (lf 125908377215173) (lf 7896107279136445759534) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 1130517868833275972) (lf 1925349) (lf 1925349)) (node (lf 3506477) (lf 8560027923010472411158) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7453250302387237781643) (lf 3277173) (lf 7231952435987167510576) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 954862082686615568) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 9371909876321398472788) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 1062939681140604964) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 900805692213452828) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 7527091322972686172188) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653250196) (lf 747682759824424974) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975031351) (lf 6051171644292049518604) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960965571011592206) (lf 1008901984982138926) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2072765) (lf 9298113863140357341214) (lf 2072765) (lf 2072765)) (node (lf 8389369941) (lf 828753594659684379) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 9076536752677232869390) (lf 3293443) (lf 3293443))) (node (node (lf 11745452171) (lf 1008922871206674499) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 9371954891426951331886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 1130531063778312272) (lf 7047258181) (lf 7047258181)) (node (lf 3506487) (lf 8707745990788493377558) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p32618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc0a38f9e90a710dc8fe4823833e43e240dc71b063d13fe73c904d208a13fc396872f2096414c82886250a0e1afc8e48fdb239a404c02891c5103a208c40d889310c62244409887d111a214c380920100de10f481d860309b61b4c901c76d0a8948060128037236e40ea8e4c625077a013c8d7882310c6223438282e905ea472480944ffa05a480482544fb89f6155c27f520182963e7c8ffc03300d147ce03b91f2a3fb40b48fcd1f9209547ee019806aa3f301bc019814b1f3d47de0a4904aa35b0dec11b47cb8e3614aa05cc0b9103d1e5e8de91b6817322243cb80b88ef318a40288197077a01dc12391ad0f061dfc3bc880d10c6224c41287cb0f2a0ffc0e2812901710fce1e183f2a3e747cc8e251f587fa47ce05e91f1a34e207a8f7c5670ac214928f6c8131126475602891d4a3d700c403451e98ace14928f0c3c3007a47828ebc82323ae1c1286cc44d0941192e32590d8a3cf05c405451e584ca44c28f1c5eb0bda008a8f0c47707e1477e28d8570a3bb16cc2b846238c460ff28b5d16b0f99476e38585f8a3b31b141b4474f8ce619dc3a7915e8e1318941de91af0a1a208c38491d790c62232217c42f0c16191a3c0c781103122164488884a3ab20748be51d382e204428e8c64d0ced473e18581d28e0f1e843df470384020da22eac7070baa1c0a8e6c6312269472e44b88670b91472631891c7833e074a8e2c3bd0c4a141c1ff51c384ce44c28e0d01f04ce07428dfc6bf0e0908be117822106d146f687d881ca323464440851bb8bde1a528dcc23108ee02aa8dbc3bb0c06136c1ea516b901a20941fe417382e619f21fdc3bd07f514b61e2843122d514ae295855f0a5946d62668528a3671b0430a85f8a36313741ea4871878621c28d7c6250a1a0ffa190c187232d0c7e18f8355064146b60248077000946ae01a91a980b201ba8d3c8890f2d469600580070271468e003813a85cf1c4c38a813c85c70b9c1a682e2a34316cc2018524a1f3019487c5101875644020a0c03100d20044055413d8282004c09e51338e2a44ca8cfc19d007606d28cec44d093919f6072810e8cf319f42ef86788fbb21ec3ee44ed89da15c28cdc079014d46661d18318a32f039409d51958bba177c34a519381262c6a8c8c89110360ff28c7c0790199463603c80aaa317067c0eac63b03a945461ce9150a3130f0c2c4858b07e9228e17d88a30ff7223c3fd518780f202a28c2c16302ba02a28c1c81d112621f28c0c1a103f6008a8bfc0150bf145f631483fd877a0ff243fc87910fd45ee14f8368a2f301040885177833e18dc2fc517581ce043a8b9c63700ae074241ad167106945c60fc8274a2df375415a8d3c907f223c41f516d819a12728b5c03707e545a62fc87450d8e15c21e9c3bb07a50fe61de83f8a2cf224440d51658aba15bc23d516380aa01aa361c7450d8545861dd85ff08420f4a8afc22306d11b0e3618570a2bb07e403e80cc8de71bcc3aa476781ca0442058c5bd075a1d9a056c0ad001202c28adc4af01b145662c883d908f51c963a185b50e4a1d928abc1590722048c0c0515587421d0c38587648eaf1d0c1d085b10eca18cc1bf858d0eae193408c51538b62453a8a8c1f9052e09ea8a7c74307421d9a8a6c5130f0a1f028a5c76b171545262cb8756a28f114c3a385b90d0e1d9c1ab865682331d043aa87570d82183c2fc41138226002c08c5145833a00d430b82d3037501ce039800700e1450e02083eea283135424685268ef700143bd8778a27f1d0c38587650abe1b3289ec8690f57223c3d5513b87561da289cc60b07d944de3068646a26b067c18481d2a2670e9c3b14f6b8c9a08fa277c22d1ed513ae27584ef0ae144c60cf863103a109ae03e826b019944be1be8192a25b0a9c1b4512b8dda1cda894c3c5086618bc2075127853e0c6a892c0410229448e072813e8ed31d0c3b4511f8786447a890c3c3033a010c011511f87ea12f41f94d138b2215c23c0c7811101122624284890a3a15c2688cd131a2215c288ec61900860fc288dc863103144660c281390032033288bc03f05b6045203fc16300fd098e131825d06d1215e43c8856a22b162c22684bf08f5444616686170d8a1bda3dec48d2221042608487bca2271d0c3b35111891609ea887c74303aa18dc31d8768a21b18ec0e951038d26440a885c19f03a944260758138a20f039409c5103889a440a084c89f10c9040e0848103004544162c884f6a20712f425051018e8616e43498766a1ff067c31e81d490eb0dec1dc479191121e423fac88910e91e2e3c587f49153222445450fd8e821d5a87dc893102543e631e81d2a1ef2194423c89f108d213e3d088668fb3225c3ec484b90da213a3c2c785109543d6427886d0ffd43ce2cb8480a1e30dec87250ef8fde223c3da50d98bb6436440847638e861d8a876c64d0ce943ae0fc8276a1d3435c44c50e78342068c1b450e583f208f23d9c741071219c43ac47878f0e1e7c06c47a1912e1eca3c4c7890f411fb644b87eca1c70f1c1e48570a1c3132428950df82ae161c0b548718c2a0fca3bbc77710e2176a3f3c87b0fcd1f8644f87e0a1bb133427c4895912e225286dc89f0f791f1643687c4913b227c44e50d9912221c286bc7890f7143560ab808f02da0364869c7b3112e1e6a868c65706c615c2867c4530935) (ReplayFast.packedGroup 6 0x488e02b888ea44300ac8a484bb1072205290dcf110a123c9a90ac6112419481e817905503c240528fcc4f310e147962de8188a39b16c42e7445188a201fa6b8cd6f1ae215c22e8c04d22fa4704825863103a2090c0608795234e43ec40f83fd0ba218948218f3108be0f4a8e0c04d1e3a403c8b080770176204e3ca91a721f6207c40983d2a367181c32351af81a6034478f4f7b8d761a847b7888f1ef545f60269139103e469c05d80c100ee091c78f5049a09240440ef901ca2c33c7422f900ea0bb40a422f8f208d531aec354905ca293117c8b051198e761b0439c510f804e137422f83d0a1ab009c3bd50d18e4e1b0439d489f82963e8a44bc14b1f2d224e2af856709392246448902303ba405a448c1e103d2402a447c267111718dc0e848738aaa21ca444c2e9027921ee31e840e90f318bc20748738ab212723a7c60f0e9d1de6067877890db0dcc86a4709809e1c22431c05b223121860cf910e90bf1d1c868463f878618fa42ec05300d1216e315864690870f0c8d94757877a46ba379c7410de51d363ab915282d7055c0b5417d82b205f20c1c159030506ae39e874c832b06540d5416d82ae05b20b7c15702dd059e0ab816682d3055c0b443cf87760f3a1e8c3bb07a10f5e1dd83d6830305640c0417f82b205fa0e2c19703890ffe1de83fe8ebf1cfc3af4401877a1002407c4232435200640788008f8f203c3e347bb901e1eea3d1c80f0f45203643688428f5f21b43d74783901a1e0a3bfc8630efd20c643d8830905321ec41447d390f61f4a3cfc87b0f3d209e44788268fdf223c3f747d1911e1f42402c89710091df644b877c81c7225c071482d912e20b2403c89f100d1fde44f87f690b321e444541f7911207da41cc88910711e3e449878e8eeb22443ba45db90e6176a2a9c8610aa5202e42e85529013217c2a9480790b2154a402c85b0aa50d2640583488fab201c1a447a590120d223bec805069107de3ea81f681c71e9407140058efa00123bac77500091dfe3bf80048f071e0c0024623809a188a8a1c05523d544e6028917ca26f1d048a451358786450a88ec3c3227144360309134a1ff18c489b426b80ba09aa078c16101e11b363a286cc8407068410147618e861d823b2c7430ec907460cf81d0839f067c0e7417982ba05e20dec19d037906ee0ce81ba836f06740db41b9833a06e20e6c19f03990fbe1e183ee87eb0f0c1fa46578e8e195a3aac7410ea91d4e3a087528ea31d043a8440f878a103a154c1a30551135e1e484d6836b06740da418982be06223acc7410eb10fc61e183f087db0f0c1f6504b80c2443227fc5b909fd411631c9044a05b01848e6501f80ba4792392c3a70e4902c63a180b09f3f019487f4e79878644723d9c5970f651c0602680511ed918fe23883f086430d741ab831a80e301c431f42d9899a14920b9c2d902e501c673c870100aa0f1403890f9205a407c825814b1f3e03940cf8033004618f42018455232e0c840c291c10941407e73c870121f240b402a91f8a0271e4c4084071a02601c40ef901f03c248528e0c19f1cf21c0402a807103d24702120c055240d08ee11d834f04813f6e2ac84a08e031c047ed521f80b201a289dc4232275487603b80bca43700b489d52198c9a19ca31fce7900e218fc3808fdb00aa01cc03480370881485e01991728e03412c3808149242b0edc81647018e0201c40ef901ea427104403951e18c2247828b9c05500d11ee63dc834910da202a380d0130e02484a0e9c057033e45cc31b826d04e2074a909ce791f3e413e019888d80ae01a2380ce792026015c0cf8071111a412c380904ea423015c82847cd901a1f32907c03322c5074e0e9830386060da2906c44d08fd482e029806aa4131934867470186121c02827c1d30c6e1a7c8275207827e002c03452058c6619342fc510d833e0c5c88652018ef620728fec5670a5d0c2e0cf830b0c76073a8fbc5bb23bf113424d5051833e41428d8c867107b225c41e513b877617fc8d844f1877a44ea276c4f109d90f561dd83d483ab01840cf831703a9475e30f83fca1f3067c87c51cf818a008a8e5c5890b9d44ee28483fea1f30c2487c5053a39620f2828c63b239d4136327857090a7089c1b444ff8d2644ea038c4ff0822214c8268fdb00c601c473c504da096214c27f8411028e3e7c73c805923f5148629091de892f125c2b85045878a018c291840e911b412c0a5902c90a7413482283bd10a6011c73c805500ae3f6c809862923ae40b4396872f2096414c828850905ea22328ebce7923ae412a446c6bf0e0a223444551d790a601540a48fda90a7411427f904b0822214a251c44d0ae1127e24f85610945472630184e10dad40ee0bd813a90a7105473c88532075223643c88210801220605e879391221e4a43bc88910ed01d603a80bc90fb061409d4853806e01aa401c89f10060d2227fc4ff10a6016473c485389fe011c826904510a639e402a80571fb6404c314872d0e5e412c82990510a12471435f82f523ad21562d785ce90a740b473c805523ee3f6a40cc60723a1204e2e883fc8e03051c7ed44ff9cf2413427f83c50c5e10dc207850110a61cb4397904b20a6414435f887d239a01bc809803700664804313903b1f3e206440984dd0c06218c4498881111a215436992030e0121f68258fdb00de)) (q (ReplayFast.packedGroup 6 0x10440a08fd10a120fec40e881f0f1e469c1e7843d0a8a47ac00988731126051c7ca803302e2043c08885d78dda13d22a2d00f01a63c748b080770056026414380bc879f01c406f811f106a402a0a0c0d3082201548a18141087a20d20a0cf1d009a403c8b0802b238205ec8cb8f9509ba49541e885d72321037e3c6804d00e201cc20886292272207c41291a70f9a037c069824701820714380814102463f720a0c78d009a01cc2088071227220943e6862901be091c0e280d3103e469c06081230f1a0134039841100e244e441287cd0c52037c12380d3103e469c05e80010e02050421e881d21f6047c9188fd7236e1cbc7f240df80e6050421e84110f1a01c489c881d21f6047c06f902120363f4c2a291af028e052401891eb1f2e4064008801302e2479c087811108b20b5426c90270c060f3a2a2c78d023e01c4039841101be3f4c810850907ee48820a0c07308221e340389139104a1f3440f91a70c52013408f814101a6091c06081c50e02048c917414180e610443c68071023e037c9178141235e00c48f5801120460fdc03884410d5a409423b91e7247d050608f9021023e01cc208878d00e2408c1fb80df245e110401b8509082244e441088570d5a409430885c70282151422c903281bf44e440e8197009a0ef402a9143235e45f478f817b00ee465c09d8f9701be4352380c70101811e3608f807300e21e348059011086e20d635d90168f1b01c4039811f106a412421e9039208e40743c68f250062450c8f58fd90022004c41b81471f3a05c48f3810f0222164416a889309e91e3612380d300961e3241ac43700b210c48f591af247a077c123804b207e3ca43c6c0770056117c05e87950f1e0a4404c470182f622240e244bba08e10c481e411f80e61044038878d086e10f408f8f6d1eee3dd47b987010c5212ec7b0850907fe208442c81491ee23dfc3978f7c8977450c8b98eff004a00cc22f8f5b09ba47b41e84141a27220d425d411f80e61e3421e8437082201c408f9011202a05047e88149076e40320a0c055228645cc78e800b004a034409d817b2381047e039878d082201c4025811f2272207440f90fb0f1e469c41c8f9b0282025c793803123d6450c00880131fba492c7c481710222029c26c8231079e180482b4f89876e3e8204bc0d1012d0506038807308223e6c89c882110ae207c41c91a7103a1e3c87d804b087a41747c480d1028200cc03480110026481c788921b02923c842e3854509b2136c08a82d51e5d0506038804b00e6104489c881d21f61e3c40f91a71072208442b8f9b087a41747c480d12076050428481471f42171c2a284db0e5e3e927c4c07100e610dc20880971f1200cc03480111fc205c4054845924893f86038921b24413e260398437082201c481d925102833e2401684dd07a2116422e814104623f8281dd03b221d417640f8839234e20743c790fb0096450c8b98025006646dc8e980d120b9474e8db809720bb3c0c79784dd07a21cbc0a5905ca21f3c448878f889f3701cc20880712272208442b881f234e012c21e903d24920344791803123d6450c0098fd70a12495c2a28f9b09b2474a92bc5c720794926039843d207a01c421b92491fae49462849220a49301548a191731e46002c03b9249027548ce1218298823f01cc3c68437023e450c7ec9233076e40aa903c171014e044405482310b22113423c48379fb20524815411f80e61e3421b843d20720eec823804b032e10440388f2501a201dc015845f240e3f6403892210b8e12ec41b811f0ef5481e015804b032e01548b980331f3a137492a478d8f1a481a05dc0c10246071204bc0770056117c05d8097097605ec0b2924d8b7e064a903c3b7240d1e363c68f6d1ef207841db8f708f1b1e3492690168f1b0edc3c6522190e6171c42a8ab2a37316343a8503389b20fd23c6c78d00e6110401b9033206201a402a9252a06701cc3c68441006e01a402a8011082201c40f0902b1faa44e4284881f104220e442b922101a23c848dc86ad2065488620880710b8e12ec2a286ad08b21364819861107e91e36039841100e20164218878d1eda405c80a91eb1e3a03442e3900f1e3a4584910478d80e21e3435b8f788f1b0edc3c6503b828e3c0a814c80f24a13e8e16a84f48f1b012c0cb8073086201642088071240e40a435b91eb1e521e3492b8fde8f1b117c015807701a20eec92a903b09b213743c68fa3012e00cc0b28766a4ab0eec068807708be40ec92a5259900e1ec2814d03f03c240a292bc0770056117c92b91ff1f45495e1dd80e109ba1dd492ac81107a140ee3c987750176037c81d525382923f7a928d1491e05493e0a58f5aa49b1adc038524b88b21174055823120ad49260bd80baa02702f480983d09f433e847cc8147205d46fe7ec8fd71e22013403b845f1027204c05e4f9b9f36051c81e5149805645227bfc72d1efe0bd48df52478c060f52922c5c70975490e9208b6d024630ca920c127024a2d6a91fd021028e3e5a91ec6b7204548ee2dd83a503113e860a281491f4148ae91580bca47300dc91bc60b07e148d614f82dea467052482352319faa3f440ee8fd2a45f3f447ef81df1fa548b60cf8637238e008c15280f091232244818900d03be4062915d1a7000946f68de83fea45313746295227889a11ea912c61f2321) (ReplayFast.packedGroup 6 0x1d603a90bb00b202e423e4075890602e47ab803121920fdc295807307a2425403a90cb0176077c83e40bb882240242848f87009201d4865861f07fe207487d80570176430c21d90b5101e47fc7e740bb80ea432c1e886bb212901d620890090a120fdc7c3804907a2425421f90c301a60fec40f8825093e469c3e6862b017641f402b83f7093e07448ff824300e902ee02483d1212a091c31480ba890702e42418f568173402486480b91f0e12ec02984f089770f4484a84bb217610dc21a90cb0d76430a25dd0c9201202e47c3805309760fdc284852b0ef217448654779810210f421f90b5218609c422f8aa28ba3014c1e8909503be41f40b986a3219912ee20883d1212a03548618435111610fc8ff90bb216a432c7e7804f0a1200ac30f91bd227502e680490c907a2425403b80cf00e610442e8817b097647fc02483d1212a016402b90bb20fa1424314824701720ffa25dc4bb20111746039841107a2425406780772012012486485d1217614ac284814914a242a40a3811d1f9e1e343bc904f20f91e3601980290056417c85a82d10c4718640dd45d1810210c421b8435216a432c8618271077600ac22f9149118a2934408811d0ee913c603580330977051c7e743d1a4260f4483e9223219a015c2e88f8709e242ec0268623103a207c87d91a711023d5c03b878d2186034405e82432262432c8a484bb21691e3686483d120fa015c44590b50f1a3f3c4408f57004e17447c39223219a13c485d8623103a43ec26e913b07aa432c2fd8631112f10fc323488b806e10ec03648818ba23e1c1e8907d2446433427890bb0c46207487d80570f1a3f3c018806d110210fc21d90cb2192203c85a488187a241f42e8922309e2127a42cc619037113c6278843500e513c61e8907d244643348618073086e1a8486543d1a192484c3c68fcf10b2432c440805509e242d401684dd00e610fc21b90c3217644e440e90fb07aa0f442fd860508be417c7ab8035111308ac0dc4881a0121e347e7814721912166864878d1f9e076c82f803522e6051c80440e181c201dc01383bd2402025a41cc03503691e3686480330f1a45cc80448138b6614923c6c3b7029242a2382c43700d917462e883b7215117462e8905f0e03014c13945d183ce0764865901f20f913c601b843d00d9120e018885c88fb47ac7ab4273806a01a2138c47d0ab2120a0e9d227089a155424d417384e6222a06fc3a50639025e02784f080071b6c2fc40018002037c0018097093e33f467d83b303a5025e00080971ec23ddc0a48f70812f000406f80571eee025c81681731ee109b635f91b70e0a216440b4173a3fe493a04bc00101be000c0398057088200dc24f8f77209633f467d863703a2471c138826d061e0c241b48f7102961cdc0b98f5a8007000406f807300e210dc7bc80571ef5000606f805700e610440388097086e10f48f5800101a246bc8ff80691e4a3c8c793878d1e06009431184dd103a43ec25883d08003037c04b805723d618c40e8824300e610f421b841100e2222402680030ba20004793807708be00ac409400180ae18c40e8824323d61744026870124363c441fd881d103e43ec8d380bd000246dc79781490e5e3c82380c04d00ee00ac05e91bf234e142440f83fa8ba3013441c870123e20fea001c889009a01c406f809700ae47ac31881d1048601cc21e8411205a412c44091c300063c9c82d80770c4a47d2001c04d112e227c8cb817b000617448d3802b103e4714798489f913e3c840a58f02913f013403b802b017a1e548d384dd103e47147d34897809a3c8c8f990429113037c04b8073086e015c038849f23861af480e4075809a0fec46a881f1126469c03a922c910301cc04b8437093d20e681e85091fad01ee113865100f51e5603b845f20251e4e1cd83b88a8b1f743d24097812e0fdc039844101be12ee01b888c82830a7c16e40c18c76074204bc071012e037c060805723d646bc039841100d200dc220863d21f207441218545097605047938fdd00ee452402488811021151635e91af0a8a408a060c09700e603040a0902f03d24082380cfd71e46012490e4545a0363c7c8a4845f102a20e492240c181be015c04b91ff0182222208fc2010bf1030606f805723fe01c435d8897203102fe307873a8007030400180be812f0edc06f805700e2025c068811f23d63c9a08fc071012e034408f80df00e2034402b91eb1e220524790411f81be01c48a1878d0d423ca204bc0df00ae223c0398071023e025c00180490a8a3f7c3508fe28a8b037c02b807300e2450c8b9800b006e00cc09d844102f618f40e88243017e1e5487d889e823f0a0408f40979dfe037c02b888f093e025c9299030812f037c446803300ae47ac0398431111e0a0420880710e02151440888150f261e4441c80970d423cb277fc0df0502015c039807122e600dc220863d03a23bfc08fc11f02813bfe02b9173001604ec0bd824301821e5487d8033006e450c44fc5451113227c8184545a052151241bc5650ade127241ac4f307e91e3e2f386728f1b015c44791eb1e591c0606f8073086201c480d854580ae223c3509040879f16ec0c4407b80f6080a0a0d047086e415208fc0572042223c350905881bf037c038811f0d7a3dba06fc0df202a01c408f80df20161e3402683f700e6))) (q (q (ReplayFast.packedGroup 6 0x9444ab83d71b4623be01b8ca487af255c66e8db504a20f5c10887c98f9235921ebc95704a20f5c3e4c03519490f5e2ae856f079612044ab8cdd1b6a118c300825106a20d8c11e8ca5032b35940ae8ad9004a00cc69080f902ba06543e4911b11de0f5a4abc25106a20d8c11e856f0aba1acc678895709023794660803519fe35dc4af8cd11a22380421f81e51c29344606a845f14bd33466fa815d19a233d652e8ad701222e9a668c4151c1d257e3598251198200d46bb81e51c2a257621b807292af00dc66048ef81f62b6204cc077019e026245ac037006a00cc45a815d15b203e407d8b950dda2eba45ac15d15b20d442ae835f0ad60b9427e8b9501fe2eba34ec309234909461a88363047a37744af835106c608f40b0835902c609446688cff12ba255c13b819f004622d4477869d19e923be0ae924e916b33fc0ae88ef116a33c24abccff12ae33842b781610aca058c67e819f00460f142524cff99fe492c6784cd184a2257c1a88363047a15bc0b083590aba058c24083c30046067c13b8ce119fa255c67f8cd119e133fe105820f1aed33f667e824b048e365a67ec56f0aca15742b58cff04923442670c16302be0332128c95f06a20d8c11e856f02c20d642ae816302be36d466e8db91aca492410884810786008c0cf82771afa255c12880cd1a01257e1a88363047a15bc0b0855d02c633846da8cdd12be3594924847f09020f0c011819f1afa17b42f281db19fa36c2924cd65042205840b1895d08c2118c6d58da30786008c2f283f1087632924afccdd1b6a0d441b1823d0ade05840ae855d02c6067489080230902368c231895f120a023c4644cd199b6334466c8247041a255a670c35106c608f49248ce106b2494413a925124ba083c14589569bbb05840b18ddc99c349241a88363047a49442b7855d092211fc670925d99b6075c0ef8cd908fa33b2670c16102c6083c4ae8ce108c244846c4925b83ae01c26eec1b9033a178c011495d82c2058c4ae895f004533866ee846108ba33826eecce708c6377292bcc9d03ae328292ad25503ca077c6b052559aea075c6c7524986a20d8c11e816102c649240118cf1033a35dc105815d11da49544ae809111654956678819d1aee082c2b7855d08fe124445980cf1a1949261a88363047a49446c9924903ae35da928c56f02c215740b1819f00460f0c2f184810d6633c492881b91aed49460ae820b24a1494e0f28ceca4a3257c927c8ef116b024445a495782c2058c4ab89550045492e1068cd8a493178c0dc4f7f824a05fa179c1f30e7e08647bf87d7113a1f843af82f304a91bce2c983850de5491e04a816ca48b184430784f4a47f16dc38d81350a5148f63a386530ae148c62bd900e821b043437684faa45f04b40998022a45b07fc13d46e18dc21bc42fc5221851e037290ec57b23e9486e3d1886ea40f185479283f3240302840bc421d8ace15842944217843a0ce410b51fd816612928fcc5b323fa12928fac373011e05b28f9c44d090147c62ca86e523cf0e2c3aa51dd899214d4273505f8b36417a162c3450589474e2d9840d094909f638985b50ec909e613e835704f1470638984fea37f16c41d59112a37b163487e51bb8c76073a8d7c6d1058546461bf90fca2fb155c294516b80ba0732143c28703e6197c04a8218a2c3208c24f515ba08a21ec18d51498fde0b0289dc45500fd44e630981b8a21f17a48dd50f98d923e2287ac8030fae085286ac6e705bd1fa63f48258a19b16e48a7505d86da0a7419381a7057e417410e50cb8c2606da864c7150ec9430e07e8fbca1771cfc39e8c668fd31f143f450b5868a0b02854c6170c261d6284ac1f3050e086283ec6610b0606aa82fc38b21f941763f787daa0b70d1410382c0a0b31b9c3aa50578a9a139a3bfc1c72331176e3bf85daa09f19343078672a0931c6c2945047853e0b82821c61107e5410687a82faa07f0e242c68754a07b1fec3e0503b8c2a0fc281cc637039d21163dd8844a06708dc814c6130375409e2668526a03b102c2fc501b83820be27d3c5e11f4d405e12d87e70ff9404e03191068f4b0a740e087a50fce0952808c081034a08da807c0f902d5402626684f49fcb0d5c11c4fe38a9e11a2159c2b310053f7e7ef846682df0db42be809501fe05ba7f0cfd702993f7e41887b69fbb212c4524fd98c2e06da7ebc7a10f513f4630882371f9f07f43394fa78bde19ca7d2c03f03693e8630681b69f3b024c05b82850306456c7cdc79f0f853e5601a81b89f13039c1544f878b621d9277dc4e1248d05ce02e817280eb01d477d4f7f90061f5c10c4f7d807606e2797c6191e5d3c4601f8f109ef70da4362c6c505513de62dc87649eef00fc30b82db03753dd6424850e9ee700f41f74f718c32010c1fa4f6d84060da27adc65504053d5e1d387649e630b4c0dd4f2f80860fca794c42d0c7d3c9e30584390c7d3c9602091f88c7f00f431f4f2388d2125e41888088927124c24b4f118c1a3bfe16881ba99fb10e4323444f889e195a462c29f0639227e8b581c4911718bc32348818c7a07423c6c83f10151de630b81ba8ba3015c13944f1853e0e8c18e44bb8aaa14a2241c5dd037111f630681b8817313348ee4075817201d21e8c4dd07a902e61e890950172417c05dc03522e502e60f281d703c6432c83e902d2151) (ReplayFast.packedGroup 6 0x338c0678d02906f335c0678cf88d530ffc0148053116a0d641a8850907720ffc0148053116a15940ae815f0326015c003855d0b9e20dc354895d828e3472354c029000e05740af81930aba15942e7883707fe014c45a80550ad60164293835906c6015c13a86a9028e33da45acceb019e341a41bcd97087601ca354c16102ba057c0678247168a051c0918cd317ae14b6197810e87ff00a4023836306a205742b283590ad6057c66e83ff1a0203446528dab00aa015c02c8d451afa09d46d38daf0a4e065c3148509032614b4565808f01222cf45ba823d08de4452296c3bd00ee02dc2008aeb103a0474045877a87ff014c652420b8bc6179401141958c2200dc21d819480530ffc014815d02be064c26080728053094429686a9041600a466c8dfc80530ffc296820b0d5218dc0148251238e20dc3098035037607a41988dc4906f082c66d8028841700a435d82510a5a15bc2ae83ff033e497423d86a919b205cc014895d06c605841a881631bc2117c41b83c5004600d401982371aea34cc10588b499b305cc2b7856519b1257629686a904a215bc2b2817312ba33b466ccfa309392576014852d0d5205cc1ff819f0ade05842b2816312ba00d401183c5093925760f28cd88d5325741ff852d033e00a40b081630d5237f46dc83c5004600d466dc1e500e11aa61ff852d033e15bc0b0856502c61aa401a8cda8d5300a41ff852d12ba1aa42b7855d033e497423d836306a208dc6738d111bc207946b64cdb80460f1424d46a9840a377466d8ce704161aa2673d25319b125762b783ff0aca257424d4cdb99ce082c038452d86c60d640b1815f0a5a336c67dc2770199336e29692511b1200a488d924b0d7637c2296c35106c6492411b83ff0052094466d8cfd0a5a33ec0f28d0b048e363a67dcd61048e33ea296c64d0ade0d442b2855d0c0e20648b28675093a050c2964cdb8052336c1ac836304ea49441a89249046e0ffc128815d0aba49542f285f312aa23c410580951ade25dc8b2925b0a5949561ff925524bb05840b183c3006e008a92ac02906c60d44924823704a215bc2b2855d08f6495440c84a099b7492466d8028a4b7050c33a525187ee49240148db924964952927ca97146a025452e524b84a219341a88363249208dc1ff855d0c0e20648b28675006e10f40a1904299b7336c0eb8cd8a49309cc1ff51e3833a00d4011511b86c60d640b1815f019a126413b4ddd806a37726c4cd8907fe09cc92d802887ff0ffc65a86bd00513e8e30383c50c9a45dc31e856f0aba0d7c2b58823085e1c3c23d86cd0db619ca6e0c19f12af181c1af856b0c9a17e4397872d0d9923be36d875487ff0ffc65e895711de15bc2b28dc10c5e12926e0c95711de09443038fa30866191a4abc16306a20d8c6e0823711de05741ac815f019a09dc4ab90fe9b8337040ae815f097e064a7d1c56f0aca12926e0c25106a2157433c875506a20d6439783b8983f0cc417048ef84a2307c6e0860711de47426e0c3ff197936f600781ba9acb235429888ce91df18ac4774c1f80520ffc128864d06a20d8c11b861302c60584890819d0aba15ac6568cbd0c56122c65c8dbd004617e401f81ad192a13dc26e8dc11942359465c8cb102ba15942b58c1e9b8332e4658815d0aca15ac8e3870f183f33342928507183e03e45904dbd8c56184c1a88359001e36f465091c703760cc41dc4dbd801e184c0dd81dd066a32a26b2c72d0f93077465443ff84a20d8c0b0835102c60ffc6de8d651b82448411b87c89b83122c6588417195935961ff802902c2058c6b28fa29b7b0ffc0b081631b7a37048908fa3996a10846564dbd9b7a370667f80289b7b0ffc014836302c20d640b19121195a105c658848d04f6077c4408ca08f9318443e443ff87fe32e26dcc56f0aca126a1ffc02902c2058c1ff8cad1acb448467fc1e519393166020867c8f9311bc8e843ff87fe00a230ec16102ba00fc08843ff83d2323c654802b03ca077c64e8ca107fe203c8db8c951eee33221ffd051199a187440891670d461aec6628cb50c6e443464c8097091632c2184c64d22ed00a6014835106b20ee2014c0291b6205840af83ff027604e4184830d1afa1f242b585650a4a0f140b081630046067467f43ff9b5e05840b18d4518b20ffc1e18d650046067c6be43ff87fe365e0b0815d0aba15ac0888fa3021d35960148db102c2058c8908cff83b63592668c6110329316662c8dae8f93076c3e44c599a8a329401983ff828e34820cac46f07e100a666e856f02c215740b181950052008c1e18da307fe36ac23d845f1b5e36ac2b2855d0b9e171c4f643ff832a257c12886070c8e10fc6524029805236ba0a1c6e50ea900a60ca8ca500521c146d34029832a257c1288607005210443234029994a33740ce8d650052067c6be819504a2181c0a1881103b2367c1ff8da3236e1cbc6de43ff8aba15ac21e872f07e647ec27c4143833e35f40288629033a35940b0815f22ce025c8e283ff1a8a37042808143061a07646cf495f82c2058c8f14195832a32924abc4c1032523be25e8646832b23bc1288daf1b4600d46b28605006634841a88363046e33740ae855d0ad6137427b89571b56459422f8195162e023c55049578c0e15942b5843f0c8e18bc3168da71b82149420a850718b10f5e318864684a3)) (q (ReplayFast.packedGroup 6 0x13dc0708d151aa6353426e89951a8a00a40f188b51a7d26561a8835f1329323e02b856b0aba13dc070835106be34ac6f78dd909ba33644cac7cd191e0b7415a899499b315bc2b2855d0ad6369c01481e3116a35c266bc0570ad6157427b8cd719b236bc01481e3116a35ca66cc057085d335e0b1816100ae067c011850913fa10bc46a82951a4213746d14c8f8f9a407c0004605991e18140ee81d9029236bc3e68d72937705840b189b71376008a660c95f0c0e15bc2b2806d00a6016442d84a4991f35040ee81d91a8a1f3469f495f81c2323c4af8b3c991f181c0ae85650aba057c3188647174710fc2e7819292bf00d44af8d73029234fa4afc1d90c0a35024aec0e112be25724e5c9cb1b9635d40ec8d8e9397272c0f381e11ac1272e6b481db1b01257e4af89cb167b352469281471b91272e01a81e71a32052c6b9495f9aaa34cc0a28dca92bb03844abc95d1b96255c3e68d7503b222346c7495781c2372c4ab8db103ba363a4aec0e112ba255c4af8d7d03c2367a4afc1e903be36024abc05712ad257607087cd12ba079c0ed888d1b0125766b481e1111a3582070c56f0aca03841db895d00a6015c02c80551a8235140ef8d5508b612924aec3b712af47ac01448b5846a3772440c5650ad601cc21a85248f9b00d434e46a98c0e19da125c607111503860708031000e0edc014420b82c2058c10540e181c201a42b7856500a6092a070c19500e601a4208843f086a011c02980571b2e181435486130d3a06e411a80e11a66051c70540e1832e18840ef8d0119ba36bc6d380e11a411aa635481471ae6076c70546a99a66076c68c469d845a44e2302c95d1b1909460af82511c021aa420887cd1bca22046bb802f0c0a330421f84351c1e38546fa861f03b6079c6c98dcf0d3a356404b881d21f60f4469b80331b2d1a7634e91729103220401a8cc091031aa41288e011102385421f8cc091031f342ae856b110213d430e82511c021aa46608e0f11021f346f284351bea187c2ff819d082205841a8835f02c6057c69b802d07a220448b380971ab2015401185e303760b8419881389103330470791451b9e22040a58d36910305840ae82db021d20de02e826519c11f361288e010d5210ec660470586c60d440ae8163015202b401d82388d5301cc660442f8ade159480f91c3094909462b78565094e10bc24e86a904a233c401e8cc1086246a2354c4a70aba15bc23c82510e0a33c2217c25119e2129c2b7855d0d5210bc23c8705a30a00c466046a98e0a36d425387cd0ade15940b1815f019a09a424d442f84a233c401e87051b6a1aa46bb816302be017c066895f04ca364c21788b48e0b1aa41288cf1094e0d8c1a88281047215bc0ae855d02c602b4053803d08f11aa61288cf1094e15bc0b0855d02c600ec3548705094e15bc2b2849d0f9b014c660470580b23302354d12108f24612128ccc1106e3434253856f0aba020423f856500a61aa4128826904ca364c24d83c50f9a379422f88811aee076c70a8e0f083e1c1470787cd1bca15742b580331a6e255c27b922892af10dc45ac1db1c2922060b0816323c520de66080b3094e15bc2ae808108fe0d8c0b083510aca058c24e84a1078a01643e68de508be22d441b8881004600d411f48b5894e15bc66085650166127421b86b71c292206253856f0aba020423f8cc10aca02cc24e87cd1bca117c02c83c5094203440b0835102ba0d7c2b58163106e008c01980351a6e35dc4408e1510b6182470e82e509fa0af42708c169103108492748378bca272c42d84211c291f3602c803724ba10c42f283f08f933cc40dd82d109f11aa60b1815f00a60332200c0651101092e02c849c848f0cd41dc40278052001c652802719260174200835106c6092c2008029004e324c02f805d00b63284652836306b20774654845b198a09dc124872d048d116e00a80170c56255a200c029004e324c02e8ca108023292123cc99194232c42b2835906be15ac66683230a5e143417a8bd6804f329401480271962019465082470803077c65e4247994a00a40138cb100ca018c1b1845b1932001c1a88247080208da22dc7c9194110067888cb907f7051c64a424b847a091e23e92568397116c40340bd82ba057c0c94027804e32e203bc8650b91009e01480271942018464c85090aca15ac1fb8527191e32940e2836306a201dc121824b198a02f411e8cc1041e298a05ec029194a18dc326869500c2326400b835f0ad640e40a38c95017a32f40f28c9d0c263ddc8bb871f0d9902f6326863706b20d7c3038dc122ee1c3c18e40778052009c6508061193214242b2856b07ee149c6478077038a011c12381c703961aa405e91a7103e10041fd861f082246cc65e46a98a12323c652836306a2057c11e8cc1041e2e8c0918b3c848f00a40308c990a1215942b583f70a4e07145384027877a323c03b80b3194a07140148047000e0d8c0ae83590aba15ac0cb81bf048e09d492b81df03ba32f4654860d1e2206ec64a82d3004e332427c84df15d203d491543ff8e2614920e2c3ff0d5207140678c8e838b1aa41ff8029008e0d441ac8c9300be017402d8cb11942326431483b91972142445a88250f9a0a2441b81c505ea333245acca10c52100241bc6a919420ffc0ef872d19791aa61ff802900aa016402988370d52) (q (ReplayFast.packedGroup 6 0x118c84b511b86aa0b7288ac0b3079d42d63a381fd06d141f61c081af0dd60b7a6d1c5ab1b45416e5e38d21166140b638a8f78a01f1f9c12d4dc5814a3712566cacd016e2bb27d1c1af0dd60b8a7cec5b922251e1e3c387c29f0b1e243ef4f7f971e34845764e019c022e92430c0c710c109361a2824d05f13d5e1ca81829e6303248e74efb84a60d141804e1d820e480270ac32b0382383e7c2916b20c1355605b83951aa9382e3ee87b69c0334845824dfd8186080a3c0c6bf0f0137d603081d09be3040408380229bdf046c17e4de587020d74165823690c3030c01141d583aa218402e86249bc30d741a782de9bbb311c0928b628d9b0a8c36647818f0233da6ecc2df05c200fc0dc4dcf85461b7c89f465788a6195a6e5c2a10045372637587329b8b16640bc4723810205e238fc7230e3d37060ff80229b73159c24d4db584ee369c13d411fa1ce047c1b44db1807611f26d7c1270a2536ae02e90509b4f01748e34da3816e060a6cfcb230c9231aa6cbc36921ce07f42fc4d93807a0fd26c7c5b90ec1363602986249b133a948348d7780ae07326bac34504a935ce03e82028ed316f41d687689ae3042c0bc4d6f8d1e17e268cc6ed1a311c7e38f85f89adb07f42274d598e761cd432286269aab16a40c14d4d897a48326a2c387014a08f241bc0b7106d3506344844e9a6f0e941b4488980762222699c1290b520602695c381021602940bc4d218b0e47d21edc3db0c3534661ec84fa9a2317e468581c9063534361ae823e9a171c3c38c85f881bf0a7c06f4d078d9e1bb40d5857f1905340e2d984a09a03024c9104cff880614aa67ec3951f3933ee1b6905a99af1bb466b4cc58c2a3312652c44d19492e8e2d08ba290fb16a47bf43d186de403a0adc05b10f900b601683d081c7056c07141f7833207da67cc37319b51e5e2d7879693770e144dd499586ee265245ac5b9116922062c5888099ef00b477d4cf186ea41f265ac5bb19690bfe30982fe8c0b0b3c30246038c2a180a42cc04310b133b61bf91bc99d7166c8f34ce7887a48e243dc06510f5338e1d0914f240a1d92670c1791e4a47ca66ed0b50425336e2c2924699b339e48f0823699af0a7c0858c1e99a315fc07d837702d533262d88f56998b0fb42cc9206998316048fa46498b0a192265ac3a901960622654c6ed09f1329690a847a994304d491d4c9da29a060264cc1831f36036a64ac4a10ab2173a647c5a9024a0602436c29310d92e8e29890e0939716f41d6876493771b9c3a949958b0e05b245ac68d0e221d82440c44d097e11fa43bc4b101b120de091817c906b161404880d90f321e6c86d882d1fc6060a40fc05d23151e5e2c584bf0b9d1d5e02084ed20851c2633891368d0b1a1c2fc4649812205b2313c71123b518961d691e485d70bac12942ff807608d40de42fd85fe0cf417e460581ce1b12301c041106915962c8844d017114b602a91228a1712f48ce445b80a61272217c01722fd0fee07e80fb14610c8e2488cfa85cb17fc1e9404f885a3342013c42d08de39e2012c251004a013c0708027194a32f41368cfe809f013c13680e1004d09b601d8604809f03841258631194a32740f18ca9205a03840f18ca919321cbc3968cc9199a038465c91b3009e1af465a404f882210cc21c8cb1195a013c3ab802f0f2d092e92b8ca4804b09440128880809310cc25040258c0e03841af856b004a067c41b87cd0c62324c208824b0e5a40b43978ccd19321b34024826d05d2208c8e381cf1962005c22d82430c4a1d5c2fc8cc5103e19243ae88770d0909b6070824b0e5a3334012872f19921afc2b2902d193215ac29487cd082220dc136806508b632c4662875d0e11092e01287cd01c220dc2b5824b1932018482591a104db470c217856f0aca44a4250424b81c232a40a48cb8804b038465c82e519320fec07082e51932328465c83630aca0d641af856b0c06255c39685290646333431382f50a1600944dd845b198a1da4625868317ae032413f402581c21cb46668cb9004a0104656824b04d90b960708ca105ca14b44ab8603807e1a72296c0e1197205840af872d1e22333464e86270c060ba42968cad1b2e092c017800702761404136c72f04da3322296c16102ba010429646038aca15ac0af9107027a018c29242e581c232e41a8856506b215741af856b192a180c3bb8957193a1cb439782e5199213e426f82bd0eca1d54612876b18451dde021869c8c07038464a8cb9195a180c397814b1951180e12580e11972325426e802d077632840cb86071992180c8db8811102e21fc4ca872d199a189c35f91c90da61ddc15e87490c9222d464e499581c20d441af895705c2257e1168fa08497038465c8411082a092c658488184a20edc440495d846211d4056488181c22574654888119792576070895d0d3a001c4478cc50d3e32f24aeccbd194207846544957993a32840ec8ca88f031e048e448b5845a19d2440c1e719391f3631891b28c0b184c11a81b881c322d4302805501c205840ae85650aba057c8a1802902761f340c985cf1102412c4e5460581c2181401989570c0a01cc0ae81610066043c088855d0ad610f42eb48b582ba15942ae815f174601ca302c95d12be03840b085650ad6058c59e8cc1087e10f421b85270c0a067c02b8023191e335c02b856b0aba) (ReplayFast.packedGroup 6 0x4a4614f83189b1b01546c64317866a0c5a947c4b108d14a3686d9248a5170a240e08e84a513226c0d54ea99d521d2c752528790c20f3a18bc317250b0e041dc5281994e32ac0f48cbea4eb1554936c5590949418e19581231cb93e0e71c8e2901a23a7a6f0c44d094936e625e90629ab3100c695c5b30935324e2d98db8862f0edc18b44ef8b2a34aa18bc25309de067c6ac829f1bc20c5c18e863b03a2005c02e80570e2a0a7c1c0926d24e6452c05b8c92862f35642778061062e44c439c47ad8f3e1eb26f0c4ef1f063564277818b24ea057c14f8381063a18ec0e88013000e01740c4856306d2087c6f0927f85ba1bb408852759ab213bc129818b026204d418b91310e661b3c376876b19122cc4641858719a203ec93f52718c7601740e84f83939602c482581730c4935662778253207246ec6bb916b1f061d8c939914b016e35627c1d26f09dd356693c832b1c7513be1298d5909de0a7c18d831922ca1c3c38d8719053e41f41c0819302ba42d4217813b24e200846854f6382463fa27b0c0531ec201a2036c05300da3d8600480cc89df356414083811f061d0c13e813d032605748739275137e2f645b18c47250a0e5405b85a9024a3d9c64c8f6303b21ac42778f60a4eb0e043a1819302ba439c13e8dcf24ea26045a38bf70656048c1c88c8f0f821eac3429281029949d613e81c124ea048c1958fe8a4eb2e0c19581271fd13e0e1298d5924f249cc8c581c1229602dc93a88631f054a160ae827d1b9e1d0c2dc868522263e8c24a8101021605d426b8570a50719fc866528181e63e8a93ec99521a6035a342c5b9116a1a148894d5984a6057c93e8d58a4ff21148ee527d853e0c6c1c090b522ca41f493892051a1549c63b58a20a40b1dac5124d5984a635645ec832b03162bb4938920524e71dac5ff5205939649cc389920505423552938c98112fe1dac5ff85bd1b9e272c3898bf7024e3f8407980fb1f462fc467186ed1d6e1d2c75d4fe186ee3f8486f4d59a4e2094c0c5927d160a0a0493f8d58a4ef0b2c1b44d598ed6313c4e580b10e2618946238d591cba126475785091d65356605980b113960ddc4de89bf0d0e189c6ac86eb028a437c93b87b7186a1e7c25b80daa4ff046c3b58c4f139602c43438d598e26311c1bb89bd137e189c3758fa301e6437c3da87ab029e14ec6ac8c34a4fb49c48c5527b8fee1ec293bc0b10d0e3562938c253031649dc58283770b0e49ec02a9173228647fc0d680371a1a0b8c32c810d0d9e06ac9388c42a4f749cc93cc76b189d49de0e09277240a01548b981872286068c15191ff001e06b401b8d0d1f460b8c67186ed06563eac836907109ba1dac6414f8386563e0a93bc1c1222a49d61958fe91f06014c8ff8fab028e41c2939c15f07021d0c2de89cb0c4a439c029806923d647fc00781ad1a1a0b8c30786c119c549c644c90d719a148161c0805500d206b4902526f839a45ac03083cea4db42d483e8d0aa3c30e040d6810705b9462e0e0832b1d0d459614f926ca24319fc8894d5580aa04fa129c33504a522968c5910d1b4e1892129c38123c22e24890829f07360ee4140829717fa0e5412985ab1b46403c34187c5037e229418d86f90ebd094e8f08b89070244841cd83b9052e2ff405b839505020a7c8b28c8d0e4a321c6aa87c30fce094c0df926d8e2a0c6a129c25b04a61a640f8802506d144868f08b890702313489083b9073a2ff48a680b724d70a241958e0ea24347845c48c4d07220a0414b8bfd229a403c64683a1171231341c88bfd201e3e74646500f816e368c341900f0f853e7605b839122421f0c3f3825b0cfe3e72890c0b71aaa060c643859f2241405e2dc876522261be433f90172035498e81c91bb0ec5478650e8a190702057c1cf83b9052e062c59791e1053e42d483e8d0b063a0c6c08d8131026a44c464392630e661b3c3768c8101f616040a791dd107a1ea28f0cbfd189a45341959267191a1a0c8f092699aee40e475c51e19d0e16ec8f0805500a606228f0d1ff00d23eac0d680fb23c20b8a933cc4d065645344e581d51d0e1c4c643812704823fa2932c0110151498e29a91e10e7549863fb87a6a4bf1c544e5525d97d2070461e525b8cd217e292bc54102a949568d29172a1c314d48704def8f8602dc3f3825285f30be41a2825304aa02cc3ae8def03110be617b82f902361d740c480b304b5494e38d81350639494609182fa9ae316546b8524b80a60f3a903d039240d49262d59156a4530c2c9145247814a166490652399126149a915d1bb24533e7c0e680610a55485605b80daa40f3e7c8b5849ea3cf03cc8f3520580660b72900cbfd171220dc626514da29a31323f4c6830fd1479e0408166a3cb1c1c6d151e3998232023ebc08f02ae1f5c10981a505ba0b8c14d86ed100632043d88cc08faf055c3eb87df1006435c14d8cc105c247863768c809a1b0e0468682dca3b71b9c67551cf8102024c0bc859918ed470e22684811a9a3cba8dec4b118e146de10086569b7336e429351a98806110a6fec3690c4a19546fe51a7a1c604628cec1a505bd462e1d5868f04ee18ec3b4517f974a3304621517797e2070462141d5875a16f481c81d50ed11a060fa868104b145963a18741191945360e08bfc8e471c8c06e5123834a0b8a890c7130ec9372e0d18dcaa12f))))) (q (q (q (ReplayFast.packedGroup 6 0x32d4226869309fe12862508de1097a4112104d317076e0de41408ffb0316341c626832b165e094c9698bc51bde32d4880811b191a1cfc1c982090fae1e6c3d480dd25e612c425b80f301f631dc6318d1919011f5e1b987a10fb2478c0b382170dda448a104c253178a1ac435592210f361e743d087d123c607bc37682090fad341e98b83b71ff6062c1408d06a1db1e7c9104d079bde32d4880811b24f237bc880876b04a62f1c59892d120b60dd432e87b70f760cac3ee889b1fc2085c68391229ff737bc98b83b706f2094c0c990ed178a31345c4832b0246440464692490f861f043cf87ab25e603cc8e79221096212dc3588c7718c64d0470e8ffaa1db37bc88092791bde4c5c88083b7267e064c05e82532296048c32e876b06564d0433c8e1d1ff601cc6328e5d195604f42b2933b1d653fee33c832b097a3fec94986a50d6e3ae48768eb49ff719e425e917300d23fe402980590d6e127c8768ffaa6833adc92a8ffca67f37bc129910125b54cf6306860905c548e62d99238a67715046415339824e048c5c1516181ae3e6e7cd817c84f3458413c53378f561f0298bc335262d0f661ec9104a66b0a3c5e2477f82621dfa999c60f0ce9041e08381b305c544ee0ff913aa663114c05c532f870635c40858f7ca65b40f417b532b85ba4c1c0dc53298c2619d2993c6ff0ebd4c9614f86eb0dbe3442381c7470e054c8e34586910bf14c861b08564a63f13342c883d909e94c762ee8db4a63704c40958022a633032c65a922d00c209d298bcdef262b0de49574dc1873a0de487382e106d204146e0522da62a09ea8cdd19b014e00440ff922d262b09d431b91c6a6270e1482c52eda3262b7c0488bb29eb702dc976407d80fa3d6a988d1eb0062004405351a7a1ce166c0ae905f234e1934058530f8b2e44dc33291a6a327023c8c94e1d8b320e0c70e4def866a37ba97cd2f90f614c3626a8570a6171f040a8c7ab02a133862cc83832386353467082dea03b128424f84532039494e1d29252a5af1bb42ca92d69efb4c1c7be82dca6132d1c5ff924917b143261d390c8a60f0b7430b82e0a1db191487652f780c604fa69bc29f1a6d4b9e38d87328f8b1f146d14def9bde476c97352dd80e63aca94bc5a90a6a4a5a6f7c25325ce0e0c97b8dee8fd302dc3f452d7821643727a9c5830cb606aa6f7d2e7031637bc70ad14b171137be12992e70706062c6f747e98fd2368a6f7d2dd25820a641dc838d07364b5c0f980b71bde385493c47c58f8a0d22799c2df0c263762330c0930cc23d4c7a38e3503c2223479953058f821eac0a648379b4620dc62752ed83822d8a900d2d517124bb46464def971248048a68deea5db02dc6d192ed0f854c0e1dc9301873e064a97fce0b04314bf609a929085f30e5c3f087f705f14bee02d8138a33b023c0f982128faf023c1b981570fae03cc0b387b10f6e200c3ee829b233a084a891c0f322454be61c787e10fee16ec17c52f787424b9297ac5b703114bce195814ca5e3154428951e39a42478a977c0911e154bb63cf80d6a57b131c95e52eb8f6a4ba63d5814ea5cf064c1cf825306f24b9614c83b8a5c716dc09a818885d71cfc17552e1871e0e5c6275121872a436c3f0818304b2167c89052df8ed62cc296ecbc525b71dac5e342eb9b461efc3e1877d0fce0baa96cc1e720cd4a263dd9288a5af49cc5fe51e5a3ca348296ac395072e2e2a969cbc5011e2cba968cb31011e2f1a967ce871cde079c74852cd82ae1ee2965c5690ab613da964cbfd15da2e3c7bf92c7811e4b163db87dd042d4b0e3db808f03e61f7410952c185120a3c5c752bf8b7a438a95ec83d09cd32762d48c9ca577434c06e4fd79fae0552959c58125654ae68c78007230d49968f5803124c94ade41184a4a55b4ab475152b587223262959c0fb02d5469e3a089cb016216f431991a6a5630e0416d823502f14abe1ce83b89fcb3f941dc48538e820e042cd8ceb20be0b54164885302f1492e8b9924b00d14ab673881db1d09094e19a8252a55703ec8ee52a987ea3dc401e8236a54b0e74950c29707714a7e08d8cb4a5370e043848741253d4a6600780210221094e950839f2536062c12946f1a3fe00cc009811084a7094c37883810e121bcc3a0815f21ce1b9c4dd92990eaa199c11682a3054215542ac82e30222003c95285f8a54f3ad40ed8e86a54b1cec321862b0c5e4a8e262849aa5434a6c129874107021c241d88193253f05742cd8ceb20be199c118874f059e05e294dc38125360e7c1dc529d8c6e1a5294dc2532227476c0c9471f8b72444c3b286870e3d1bc61c086f10cda1d4a94cc3810dce26ec11682dea4d740e46bb8ea6a3f307048074835896220d218bc09102d1012602484a484a70c5c1ce8252a1bf0ddc3244253862e0e84129506386ee437a7cfc405093d094e18b83af062e0e6c1298f9f253640e48dd916b039a35dc030839b073e418c5ec8b63016e49aa831d06324d602dc8fc8b8b25322e0a831d063168d49ae1448e389f03134c38686df0d9907de32b85f8800b07dc002425384a60c5c1cd839f24f24a6c935914b24e6070405b82891f0149ae1298317073649e494d80b324e60704935529b87620c5a94cc6ff024e39b294bc4c919394a563188738a5270cac7584317866a0c5a942c4171d9d0c5e18b82972509) (ReplayFast.packedGroup 6 0x2c1456f838f03820c9c0f98e0f20c236741a481d51599093e175834b06f64b047bd8157076a0dac0c98c43049e2f645d2905b1c01093e9608c3d071e0704707906124d60754127834898874b040c38c05179e310c0e0926320c145261b7858101fe05aa882cc2b266a2f149699089834e3cd48cf9018a0f32b7c83ac1a70cba406486590869f8303bc1544f7f8066043a699c3911a6536060fc93189adf07e45c4c3a926310bae1758187073a0ee414b8b89185635a65978c4d178a4b4c14e832706de069c07c850502cd2e26175839d07720a5c14087e50c4644045c44c47811e4b146904b89a5b6069c96f92db229220660478d210e964b12311c1870c451f960c38c05160a2e94700865d034e4b1a311c76b220230b2281c1870a062f3a225c0430c450bae1758b2f189a061c615832717fa0a2422583b106de055c1c7914d0fca057c07c9267191a1cfc34187a503e249a46c18fab20ee0da4073910f05511f966268bfd071e0a245c48d6e889745345fe83b91c1e0e7c40c42eb830e112c96082eb180a2e945ec8e01160a0dc482d42eb88961f9414c82ea988730f40e092c1030e2bdc5cc8c2d25f2348261ec187179e2e3c5768f7f053a0dc40d380f90a0b1ed43f782be85d74b041dc838d07420e7c175914b211236743a5850303820d247079061049e49aa281cb8f034e4b22225c73d0fca061c6b48c0517b22c1414481570b0e36041d881931afe03e41e88fe10f621edc3da811b0f3e1eac0aa8fc10da2310c93c862504fa02cc623927d01b6141429d8503010202442538c35100e30f422591589f83301458280f924f23aec7e08def9b1a47fa6c0c3b9074249e26b4c7e5030e3dec6f78d8126060ec40c9815f1ad2498c83c874b20e941e657680f91fc209f40938bf69ad349cc3a58d6920eb07046c1918b20ea08b4111900d06d20af47d5803322e940f68ff80330026043a790c1290b520bec81e81809b03061c5e7828903823c841d88d8102be1d2c3b58c2d0e86498c2de918b20ea45546c6822300d20da480bc00b055136060c38bcf03820e3c1448b55016e448c3a192630e96360480b90750536457a790cbcf0772383c1cf80b716a937be3f28f7b030e49bc0e090791ad346ec0e786310e651f963f286cf1ad22e946268def160935a60c387e51fb247943678187073a0ee4140926d053a0c9c9578bc525a62cbc0d3836d05823c846b48d6b0fe21fcc05687dd21ae085c10991e302ce1ac435581f101e601c481883691e4e1b140779104a55f1b3c88092df229349b41b88327053a4b6c0d391491a4149b60c38c2b15ee2e646f7c08f0cba37ba8f2c7e505324c0a82dc1a725850d261b8873d053a1f541a487a50ff6435c80d875d20b545268a487b4a297061c6158af7179e2d545cc8c2d25aa47927bdc1871aff0cac1968c0485d7061c1938af7179e2d545cc8c2d02ae0dcc05b81f305d51f9695286cf26020ee414081931ef607c4111914b24c602c433f9267030e1f946028b0506e2161c07c832d07a23f843db87bb02361e7c44d8625035602cc93647e58e7a061c937838f038209543f187e5112a1f449578371064e35fc3d252af95ee161c1bb832b03561aac0f6526f979e2bb41b88327053a161c07c83d122d743bc161514b830e45ac6158bfd165e3134646836f25c2055c39f914aa2d7061c93992e124f249bc39e81c11f3a0dc41938d7f20ea1a643d24f7b82be0a040c38f7b22d61d0c05889cb21ce0da431986c10d8a03ac010800b002618943bc806901661a1c2fc860f0c1208fc04092cf229a49f4576918b160945ae0c3916b18562cbc626914d064e03e46c18fab0c0a0da28b5c18724e64abc93c48999132435c1e84f7b82be45ac0e680610312004c2b18f7aa55f07047ce83271b060da4362918b2513002c0098068a4db1ac406d514b8d061e92891c1871f3b1dac6164b89989a45347ce8b88a01f1ba42fc4ffb97fa32341cb8d6e9bdf161c1bb9289132935be14a8bfd229a32348078b88903302dc5c446d98036003405446d587920f0c27a45d38db2174c36a46e18d1235ba130c4a50806131212fc64f0949061e19a818684a73a7c35b8ea28367001c088418790320a7c0d982531bde061c2cd86e7070a3ccc3ac4187873a02f41c28741053e0da438190e703263fec131826104be1bcc948831b25c6061c09591230dc217a42ee863909ae49b43a091910ae2113433b51238ece4caa7fdc385255d1b861c2800f0dc23df6170803f05bd3aae0b88f7c903337bc1ce81b3070a094c7fd835d1d561d5467587530aaa15642cb8193019620641044ffb83660e141298eab1e661d4a755c6e7036537062d583990301206640c873a9a0f3a9c3ae8eab20a218b49564ce1a34a01aa104d2b704fd06ce0d98def0412094c1bc832f017a0a7c1d18703143a28641d1829f264a376416f86618c1a1cea0d9c6611bde082498b8253053e0de419783a302be1c0c670877f0316497c6838dd905be0b842f181b323fe34641318dc10ece4a4268ccccb0e96330a670d3331e6519866f793170412094c0c9815d065e0de41d1829f0cc21d0c13191648cc30a7c1d1837902ba1c0c197932f25b6341c7998dd9020e0b7c170860d02e233843b5866118f1341e1d1876b1442289499247d984ce44ca3ebc4b10126037227fc5bd0196)) (q (ReplayFast.packedGroup 6 0x196410b87db0fbe1fbc86b816d22fe15cc14e83270eaa1b3c16042f384260bcc882819290eb0dfc19988750006072418f4f2b86fe1d0489b91910ea602b42ae8fd90dc61b6c8738f2b0d32197c79689ed264544161bf814306661d041d1818702be439c089910515be259c5dd836f01f20cb49598e490f6a4c443d58f0702aa053497685350236000c5df81c9103544160c381a7065a044c88286fd164603f47cc90cb1f79441604780f91f32467c78342f3866602d2109c299052a061c3b58213179e2e6457b8c2b06fe408c34183970c460bcc60242138426064a811c37f1e770e6c7054213852a0a643b582130e7e441437d8187073e0dfc1dc81431afe044c79d90cb20461d542cb92ed015a3c1478f82bd1e7d408e367872f25c6069c7cb902301f21a7c576836d25bd4b8e56f8ba517764b8614e8cdca5bf069c0f98d631f2e1e9407c8b049e7744dc3a992ed015a1cbc79e86ab1e7544161d2837f1c15084e39f8187165e2f145fe815706de07cc341839704261e94882833318994b6e1bf8142a5a708c40bc52c981660982071c3a901c54b1e09a881aa58704d465a40678266103403352c18e1a134c29240f189aa03c41b08570a2d318e48b452b789560372450c0fd23b91f8e45087e30ebe1be415652af8f821fec681525183e60db43be4d03853a0ca492842618b6609846814bf197b22e3c5f8930906da03f419487bf0fda0b0a950c32905852e0e5c18b630652228a93cc00900320452939c345053a2d8c83a8bd8a4db061c5cc8b5524da2f3a937c717081614aa936c1f320e949ae38d873491df0e244775269a1ce0e2450c5267943a445492dc38906d1483611b864d23cb184c3394cdd86de33748a451e38e0e0f428d7c32905f51e9e3d083d08a9703e41b781570a0a0afc2a587a6a33b16f44e586c919c543be87783d08a0b0dbc07c850507a1466e01c810e987b0dbc8a490ef187945d636584d5055145ae8d2867ca2bf0a9c18d4fdb8aaa3f6a451c39320b61bfc09388a2a1a3434439c514b98e20244594512395ee024460c51158bea008415450958032002c0545089803202a283cc4c5093921de1468876a0eb0a342a24d9f86de45246cf505b8b4e4c9a126c24d0ebd40f607e8b22a05b0e243845017854e1bda7bdc491079d3cd638d87389c170ccc1dc41438b26050a156c34505360ab2700c79901b9337607f916a99b700c40544a1b8bba1a5250bc627049f165c1274213811e055c10948758e32000a40cc65923211fa61bf8754849f19ac37187508007165c89b87550cca19ac0014213849e084a2a2c3950fd10abe31785f88427023c1b9815723ea059c2a582b5055e1514109424f86da093a3ead0951c16336a3e9c29d0f72336a3d3c7ef0fa91bf632c865f226e2c6a37dd2e117b20e4c5ff42f383e6023c1b9815704320bcc3ef854721ae47d2311c6590cbe44dc60c45db87221fdc86d82f702fa06fc281c0b304e90dae1d3902c82a305443da426f8d92405a03ec26f00f9081e1038802849f1ec43db88030fba093a156c31b037e0952127c345055a084a071c7f7100607c465a80cb023609d40df82f6816b061c1b580e3050202d46158b2f178a4b4c1b7832d01f2069c0b387b70f3e1f4c3ee922103de1ab410b40b5816a038c140836b0326093c311832d10ea310c3db87b50fba1fbc83a8371034e023c40c8cdc81c70dac0c38f7b06d6064c127818720b6038c56f832d051e069c79a40e3849e064c1b5905b030e0cb492f80e286d702d4127839b06f64a8212ec03b04b718340dd41f584ba0c820d4c7d10f39038e14a92db1f3a023c84440b5849e0e6c1b581930a062cbc92f818718560cb407c8bfd191a1a0c0ab836f052a3804324914907a2059c63b8c810ae6151c2a480810116020c5fe8c8d0d06061c615832d143a286c50c8a170532096c64380b501c606140988e3b23fe3d7a071c3cf018e383c887817309220c7c9068ca50e32496a05ac3970e7e0cb405980b5079e046c098814d0f4e1ea444e87ed0ebe1be437e86fb1c1e223c18d829b057e200c07181a903ea176a707cfbf23fe3ae2700c3970f621ed444e87e10f56053408d8e01037e445412b4e01863e206c37c8c870b4e1d7a281c24f0a0621d692f92de8a07093c92f8299030e21d47ce858707a2093c14a87b70f761e7c44d80f91b3a046c1bb8587030e0f3c05980d701b6020404884a7096e1dac3588a21144a31e4632844d0a0645640898fbc9b3b03e47f04875865a448a12dc15f2079095e12d833f04ad140e32c86690cde06ac6858e0e86d70a540c3836b18562cbc1968d9c86d7064c14a824f030e21d4281905b06d60cb483c436b87360ee41b58c430f6e1f747009075a4be4b6a82dc1870ed6497c616503da642494a281cb8f0cba140a7bdcc2b065a441279ace9910724062707c6cf0e6938060d3919c90eb093c1cd8874987b03fc8d743498dd21b7437042eb8c121bda127c2eb030e0dec1da834905d60ed41bd8187049e2bdc5828adf064e0a3c83a424f85d60dec1278ba5051e1f92127c2eb0696093c1bd83b5187a061c19382951b3b3a6407c903d1f59310e2c383d0987b061c5cc828f011e3dec79a919b00623a62566c6e90e75093e175818706f60ed41278349985631341939104849f0bac1bd92c1076a061c1278af715da) (ReplayFast.packedGroup 6 0x4b440d4c1a7052a0cb40d443218cba311a109c18706420a541098f9d06f630ac3a0902d183212c43eb8b55032605742cd8ceb12ce2f3c0fc839d052e0da481187230d8a301404f801301d6048c0348e5a92cf16ac1cc829512cd1f5e0c3902d18320dec0a18c210afa062c57b912301f6037486981688e4705e47bb82368e13192404892ba8dfb1e7c06e45458726416a190c6fd02ba084c1bd876b030e0c8479d87230e82166c675905f11de1b8c333854503f20e741dc926924ce0da42fc86050d8a05e4009823523d64c8c14a8d068a8b0a54109905f0cce33ac371859b11de0dec0a187090e823cec0c38d7f0fae1cac39783af052a062c0ae821306f6061c934854502f2089c11a83690d8a004c0e691eb255915160c38d7f01e605c47bb823703e215145ec87f1168d151693982950d0615144a38b63170617e4205852b2456495494547d786f60ee474c835700e635dc954906120fe45dc92e84b1210210fc841908509ba076c7d68f7720311c8e109837b06423cec37e818b0ed638546268295064e49243f887c301e603f43cf8dc5190231dc2ca84b10e450c8610982970dfa05741bd876b030e0c843a087090b3633ac82f814311de1b8c3338231045a0edc1d8874f02f249a407380f3022a181400780070066342c2fc832d0fad259e05b8c988faf3af4739875d1c1e4a7431592a68643084c14b82810dfa1dac5fe832d0642062c7fd4321872e1dac50c8a1d04260dec0c3839b0666062c70a92010b56368c05b80810f8232643d584a709620c8463b46fd84261f5c37e837b0e12050c8118295030e044c3ed8d7f1f5a064c1d78d81052a391c14a80731aee3ea492e84b11f5e10fc9258fb3006a076c7cb46fd84261f5c3b586fc91470e5c6d146fd86f6050c14b8709030e044c3ed832d0dfa0edc3efc7df1c9121d67df90391f551f7e6bb92651f563c1c92e809115da070458246fd86f60a5c0a1832d0fb6061c089874107360ccc692926902861c240c987db030e044c724807324ca3c1c37e8b1b09623ee421f87392496003c01b8fb708c63ef4333866d1a151bf63ed8187022639246cf80910f6a2fa463587ab0d061bf40aa8fbf023614d4911881b18e11f6e07c903c8faf084c1bd876b165e0bcc79d876b189a0c9c14a837b01f21fc470a839f1b0203e43b58c4d07260c9c14e836f02ae1cfc5fe914d0d061e9445181f1190e16dc17c87b10f9e059c80881ea864337142cc92470cd2489c0798ca5029a342c08d8735063a13cc80b42f3876e02d213fc4bd00e509e67ec90cb0ea5084e1098295030e0bcc7ce8b9918560df42cd8ceb20be050c37186db184209fc6028393064235fc0c58b552492048c3f887c30f8203cc3cf87ab02f21f5c0a98c1909ba11dc0408187180a2d540918b991336267414a932322c202cc91084a70d4a09e41db909a8643062c936427f830e0df40a18c2119d61b6c371905f0b361d045cc899b133a057414a839b06663cec0c5829916aa0c841cc85ab06ba0a9413f8081012605e460c80f3224a21d408d81810f821eac0a78541244e12f4608427f9e760e6c0c38b991336267499187db030245843e180b30f3e09fc3eb81c9000630623edc3331336267408d812510ea1f6c61342f385e6084a311d1ff0066004c08a42f38ed60a540c3837d05e60e7431187df178a2e946bf8143177603f43f8818b167d1fc61c985ab02461e223efc37d02ba061c1b687df0e82166c675905f0d9e19640d38d7f12ce02040bc80f30c0a0b1c1b487f103e21f7410a4967830e35fc0d381a88fbf0db41be876b030e31340d38d7f053a06a48e780f3057e062c3f5928d1c29188e3b582f306fa0ccc79d818b0c46259c4b28bc5167e33ac82f8143073216ac19686e30db62eec07e87890236049443a8bbf0fb719dc40d864f04ca4c8c1304789a60a0602311c37d0666062c79d876b05e60e740ae8295030e069c31187410b3633ac82f81430d9e3f6437186db0cb20c8414d82a50f1202040bc811500660cb47394789834e0db410b87db0fde0cb41604321a1ce1c0c1b482631a220c848cc801700421bee38d813a8c47069c14a81871c2a0cb40d491cf1f4a39cc8ff81c700aa206c7ea8125190d06a60d482170fb61f7c3e8878903de1adc91041a98d561ac40f781a924410bce1be8295030e0a640c58f3b0df63fec675905f02861b3c7ec865905e62e3c5d291f9167d0bce93986fb0e7e0db40d38d6321ea07cc5f8421384260a540c3876b05e62e6457b8c2b073a0dfc1b9808f0e82050c3118c21004a33043db879f0fba08640f8836917662c8c0c38af717320dfc0a18c21011e165c3aa86c50c0a00640058013014e01a407d8e2497670e740c3876b18561d041bf8b990c46009457b8373011e050c6108cc10f6e1f7410c81f106d21e7c4cd899d054e037406b87d7094e12dc0598c191822093c00193231f3d2c8e3eb8c188dfb03ec0a642f384261dac1798d69052a0dfc0a186fd15be2e945dd829d064e452466e87b70d9e1e7c3aa859725da2ecc25880dc8dfb0dfc0a1839d0e820a540c381a706da3cac37e8b051646009414e83271e5a464c1278597036e1d5436782c10fe21f7410a81f106d21b14302800b002601a407e8e429e5b0dfc0a18b230dfa03f482e4f2b86da069c1bf8143073a0a540c3808f1e56))) (q (q (ReplayFast.packedGroup 6 0x2a441c98281073e057c51e836f02ae1cfc14c8a7306f61a0c3d281c103e203e41db876b10ea2ae408987410b260da43028754861b011c51e8a83157603e41868297076e0ed453281a70ed62ae413c87e31f310c36023828115760a643b58ab9008e28f48168aa50b0a2aec539868306f62a0c07c839f06de236c46b83330642050c089816b061a3efc3da8345221e1fbc28282c3034a1b3c3a98667061217e43158502914b09f406b8ab2906f1ec43f5836f01f20f4416185730d9e1d523f1c14302251c26996924884270e7c1dc837f04250c360ab83970e7e050c55692b30f621e84401829b0fc6494c2d38ab284271dac55c408787be13d2023c187008e1d0c1d0808702ba0df48738709220216e414a914f0eca1a1c37c830d24c620dc1dc832504fa1cb4173883504263fc47f386270d563fcc30981db1fa520de1db8836911b43e41b44837861a011c0438d7f06fa0e84880829924c616e43b2914f0e121d0c13e82e7106a1be441b8fe9111a3d6c7b3488d82ba1b2424881211ff20da43588223268120de5e78b4717b204745fb4835a67237723fcc391255d1f961d08f788fbf07b41b447d7870e166c969905e8fa31b2497d47cf875a05743a1838b234d1dee1d6925f04fa04fa0f6c31303d91de676f86ab1dc11c260c58086816b1de40dd86130ea5021e0c980470e86021c1bd83a102be439c4e580b5030e1c24190870b1b7a1a123bac0f901223c1205ac0b5008e0e84043837b0772061c199827d0326272c395872d0e12011c2de89cb07420dec05e874322020a5493187750ef509be85a826f03751dee0c481ed06d20904742914d044a3aa23bac0470162031c248827304a51c2605a808706f6011c1d083b90326272c3968743017a439c13e8333030e1c240fc8239046e22941b48275222a04848ce800b0cde461a384c04701620e8414a9263255a363494480731aaa01a4312803706151b2600c80130199176e1ca80b71069140e7d58fbb03b63e62185c4990922110205ac3b7016903862dc848b229d02d6043837b008e0e840c38743016a0c3419080e1045a087c0dd91910ea6002c2ae86db05520da2070c04707423de4043837b008e0e8405a8321052e0c2c1869263030e1d0c37c870b01c2255c87385030bb61a12281c04704fa061c109868481c3011c385808706f602d4190818706160c3414b902d0a0603842edc99d064e26fa281c0470e161be4043837b074202d4190902d04fa061c10980e0864319b4371875281c30dec1d0874306421a140d090e701c208fa109c947133a26044df8a0f072a084a190c6d919b60074342430d86d6011a185c3b7008e497c043829706f60a040c380b5205a050c6bf811306161f6c3ef430ba05a061c3eb84b118310c1615b82b51f690bce0af874321ce4c3a109c29d1e41021e043819283df40c434f903483db03ac0904087810e0dfc0af80470e860e84873930f015a4bb44e58187052a09e40f683b91e3e1cac0a1827d1e723cfc08981ef057a3c120f7cc210a6a309a0f6c04703d7440414c41218d920aa208ec29d01af0e447904087808e064c0588693010d023687687b6810f061c05a83250766011c0c980b113961be41798295017a0e8418580870e5a035c6028b9918562f3c32e808c81af0a546b4873d0fca0a7406b838f0382406c6bd87f90f4249446218ade81af2bb41908b8e811b07049458d8920ce01cc33c86b71b71021e3a18305061a37f2042c59309e9017e1c38dc4808f084c02f8709008e02148168c790962417c32c8ceb0b361d043a4837d02ba2e2c14a8187185a0cb404381f9052e0e741b487230536020406e8799011a382c627408d8246176a043c4b117160a5450f8a2317fe4b5405b8c9901b6153c2a387990f36436c416817d08ca11a4090811d0056021c3ba88a70ee502160c38213185a0cb464680470e120df402f8b8b052a035c0d2808517fe07e414b839d1e76313c14e81230bb61e643e781ef03d61adc0df850301b502160c38c2d065a0df45c592d5016e02140f680811e760ccc116808d1b8a05e463c85950cb6430c641408d985a0cb40798f77007e02340dd81250c1a4b9c64440d7830e30b4196837d17160a5406b81f9052e0e7479d8237189e0204052829d024631e42ed84b11c01035e5c58bff25aa07b419980d683db061c616832d189e20dc14e812303824cb206bcbff016e061c6168c8d06e20df414a80d718f212c406d8c990f3616a444a8c891ea61b3c93540d7985a0cb46e280f3011a046c0928c89103610043e5408d829a4cdc0be4085816e061c616832d052a035c8b087990f3a046c09281230fc21f446448c4f0666206c0df81ed0d3e095a023c187042630b45e381a9030e084c616832d178e069c384837d00be2e2c14a8a1f14460204049808d010a31e42cc81791f4a011c19983b7189e39c4091803322e63f4a023ce7300e600cc8b98069111a10447ea804700b2403408e902b0ef64752384c05f03250c8614a81a70641017e0c5896704260a540c38c2d16620dbc02f902d18f210c6258870880bf084c14a80b5064a2cc46468587030e30b41b7839f0666313c07c8d9d07a20a7408d81270f6a141461e8c890fde069464185b7099a0b0c0c485290a4e1b3c179872d1b56017c95691ff00e610c427d49678316061c1098c2d178e) (ReplayFast.packedGroup 6 0x18b4394872d0bf6177c322860d0c0e182c52e802f052a360418845d39cf63bac75081d90d323a3c77682670d290c4603985431cf63acc75081d9065a0cac1da8e8f185e314418882de87ab1dbc023402f9b022a7414a802f1b5631ac7008baa805f0ed46c08073005e0cb41958c13246a30da017cd811d663adc7398ead1d7600bc26d86990d620f5475c8eb1102a205c3fa88a910fe1b4c2e985d9034e2eac331829708b21a54262875b0b7e1dca700cc131bfb069c19690189bbb39d420a8e769b5f16b48134d9f8abe173a635c37918d60ee25d3ce7f1d6e07647494a5d8c0e1834322872d1b5e367c5d38daf0c16181c30686450bbe1cb4394862d14b936f62c884f494bb01cc6de8a5d1bba1acc754874b0d323aec6fe8e8294bb01cc32e8a5d052a3aa43a586991d763a0c14c8dfd9dfa07641338e969b7b36ac6fe87710f2e011c54d4ba79b5e182c303860d0c8a177c39687290c5a36f432d865d00e62e9c7008dab1bfb0a5c6fe4e018cb61dac3a58c571d761c541958c309bfb01cc6eec74b0d321ac477e8ecb1dca1a5420a80e11db12e9e5d3853b17621dac3898bb6952f12cc25c8a969b8b011c5524dbd8e5a183432286071b5e367e0398e7f1d6e0764749904b1b3d36e638d88229b5f181c322872900e6365a0d9c013036536ae1bd8fe49b470d5c1dc4d9f829239a26cbceeb0e963bba6c9c589201136360b4884f0b91362626485c910ca211c6d74d8186fe1d4a6bfc5750b42414c8ee4d7b8b1243726bbd2450ce61d1c8264d75a0c61c1c0c04c1187a21c1c64747638af615d451c92db18211bbe1d58762889f1994227466b8cd61bbc3ac4d7186de05aa638d27118e106de0da81b7000e17748e34d698662459218bc585062d0c861c483209a8308046a04cd78706335a345c36f24610316062913a86c71a2c8db435186c6009432c835104791e5606887949ac7018c8ad4d559d8610847744d3786e605b229ec5370a7a27f2683c5a30b4a16845c34d038ac61272660c61507e932362d185a514ad3226030919681a702dc7ab40cf9f06033c0698e3098f316cc29340d581aa388a3eac55f0fa9103e031840e8c7b18f42fc41f7834607da576cea118f238fa23bc47715d907de1ae82a303ed321e825852490eb21d471f4c838dd606bc30d4bf79d862fdc7744c818bba103a63cc0cf1c6531de2b3855909f131c6825923b237531ae1aa834b05bd313e81c81d1074a04c41e74c4da3d21292623c019001602aa616c0e9022130ae0eb8e8c97ff06745ff4c278b361d6260cc5630ada126a608c5790af628fa082c00b054204149954c05870635c25c5cb8b1d412e3e0af8d3692cf2e3c4b34bff834208e25fecec317ef105c7684bf18aee15d45f24be98c2619ea5ecc65900492f3e2bb857515412f1e73c83ed226a18541714bc58c12183416f4bbf8c160fca5ddc53f164d2ece29f853918f92e962bd85770aea2c5a5ccce311dc2118c76048378aaa20da5c7cb8f03be07a47434b8f9d22077475a4b8b9d1e075c73d4b8381222afa5b1c3f1001a17e25aac6131f290b6e73c82da968f15e42bd857716392cfe2bc8577154d0b6e27b82db09e92cc6004800701992cbe1c08d96964715e42bd857516492c6e84b90a0960b18441f64aed8c22364a50fc1090301285e049808f158d26fe01a920a933b26744df8e7303b64b3a4dfc99d03c24b3a4cece7d1d6a076496749819dd239ec0ed8e8e92cf3a1475181e11d31251e02d805d252122962bc857716ed21d60698edc906f156424d4819a0e2428c0ed902f006a3aca3fed08320e2092485247e3871e406a3efc5790aee15d463647d58ace12923d2c543096a109a287c5a10a1d1c268a487071a651b7636e900e85e70eb417942f9812a197c9628cf8858322d42dc82c10cca451a160c003142e0d2c3b24213812a197c3ea41bf837e44042dc821284ab0edc7cc4213808e29cc1458a8307421d9437c914f0cfe1d0c8648a91064e0a741c781c120361ff43f3825504ae07c40f980b314ca0dec0f78a53053a22920f7c15f0fbe06220dfc0471506011c55d8213008e07bc160837d11ae236c5488327053a1c2414b839d05f206fc875876b1572166c19088ef26451c26548829d064e29cc0e082f98726062c17c8a52872f183c33b42c1808e29940d3836d008e084c0c58a5303de2a4414e8327072649243df87c10fda1fec16082bf1a061b3c07980fd0dfe2ab4559859521b907be109837d1e76011c0f7829714e60e5c109832d06fa062c52985ab0ed62ae42cd8ceb20be1f5c3678667008e40b455280f314a6236c46b8143064223bc55685f90afa1c243df883d23ba2acc937811b0f111c2664781811566046c93741ef84260df41968f3b008e0a6453281a706fa1dac55c8ceb20be09e430783b711b6235c36d9323206a07bc3ae8729206d0c3692487c30fce1a0c14581c11aea0c32281c3270a05152e2ae88190049084e10981928a0703e43f8430d87320be609187088427011c541832d073e16ec0238a3d15062aec186821305f20ccc548931907260a740f881f90a96069c53242f9808e2aec5418213073e28f4539828b06662a4414e81c107661dac55c82f9106d0c360238a3d15062aec1868a91053a140c14b83b514ca069c3b58505157215cc2c087550dca2ab2281c0471506)) (q (ReplayFast.packedGroup 6 0x385c30080271952364430f8e5f012e33ba380c02d08f21a6c1fb856d0ac61ab4661870109391b4e01d822b231a127204bd1ed012d1a6e3a3874123c919ee15587808ba300b423c87470e8217446f1860d0cf619cc6f3467b8ba2378c0168ddf07ee1d1c2b685630e861a6c35a8de91b4a18ac34a8269093918fe1fb802d1831187e1fb856d1a0517460168ddf08f21aec6d285090d5a379a284c7470e82184c116867a87f305cc24e43d38c56306204bc02b07a501368f58cf2805b1b4c0168cbf005a32bc04b802d0e8a1d04655804d064b185c7bb80bb85a64b2c37b404d8da6013401683f7088a009c3a2855b0ad213d405d86590c26332c4df84db03be274c65183090d46331a05dc02d0d56330a04bc6d3009a0fdc0168445004e15b42ad832503c207a49408caf194626fc71180970c2e3ddc44492cb192e120464884dd08c6314a04bc3250292326c8258736805b01343698035005a3ddc8a280bb07f2025c69481e103d2347c6918e23244634e434b8d3a87f31b4c0268035005a451405d8dc30c7e07840f48d851b4a488c34b8de8812f009c369804d006a00b48a280bb0c3e203c4089167012e14241fc8cdf1b06077c3558d431b410fe61fc8dd68a13052c02640bb9b9a45cc0a48d56805b0134369855b0ad213d401685090ba202ec6ab45d182923732284c8171a6a02ec0a38d56805b01342b4855b09ea00d4013861f1c0214246f5802d012e45cc6af402d804e207487d802d1a7a205c6ea81e103d2366c6df8e232446387c34b8e208a13187c02685690ab613d41fb80270ac617446848d170236142404b85271042215c68c8d470d721d043a18da509b631fc9018c7c9a8f01342b4855b09ea388c40b86ab028e34e268cc04d0ad20fdc2b1811b0a4e1d141ad874306c20c6439386331a3207840ef8dd31b421a5c6a1ce231ba134660a48d829a2f17442b4855b09ea00d468b91731a8607846a54d17806a01340138d190176350c02888171a2e48944074d19a2e6353a684c6d30e6118fe6e18de703d218fa66fd04b2422352c0f48cdf1a8e1a5c9118d5c99bf351c7118d5a940b43dc2e44817806a0b449448114809b1b4c70688171c261ae4248804d103a43ec66f86ab140a36da66fc0270e8e1d0413686131c4619cc22c86b919be39dc6d2404d804e475c0268d0899531d1c3a18267253928167118e10937f330c7118ca6902f1a7c40b487f807e3bfa40bce0d0da7205c30686d310b2388c25e8ca70c1a009c1b2835b0e821d0c42d90ff198e328c13b824917c61dac5f046d3902e1b4c66148178c1a0fdc2b68563087e216c4df84a48da732bc3008ca9199632bc30687470e8a156c3a08569033a1b4c667862d0bf213d465d8d1909b62812369cccb195e009c35f86d3192e3c4437c87348da7332c67b84e1102e21fc68c86d299533ddc64b8cbb0e5e052c65548598e8e1d0433940278822484c01388591e5e385223cc56d0ab611ec136847890b3484c0138e15195221647888f771c1618b439a4ca9a426009c654844b1c2932a62ad85691951216642c9213197d216601392131966107465d4027882246ac01341b586ca0d4c0da81bb0c2608f22ecc56d0ab61ddc2ec847e8c7f388c6d240279cfe32bc20882af197e18fc0138cb68c7f109465d40279c1618d466388590c320abc65f836506a6009c31f8e3f04793a0665181df194d39fe73f842308223a0402c8cba9d033a0401a8cba9d0301bc65d4e7f855e32fc20891aa855f067430682ae8c7b1d1c3a283c50c790fe628383f89cef00ac1724e618ed62772157c7470e8a0f141574e5f807608ac8c643d388c60f4a711c7470e82388a71fc7470e821a5c6618e23845a4ca270accbb195e10546594e0f9b1601446f64e0b8e8e1d140ce83c30c3217e2700c5ff0bfa37aa6eec65f0cba2a9a165c2cb1f1136c607d81512565369e017862d0c8d344e1c2858d20b129761d087648cc7048c8ab8329261517ee2268d128bbf1c6c09c45d9845621622e9c22b1b610c460d382f8860b0c1438d871518c10c166198713187100be396864506224b7418883050c5a1ca439685fb0bbe191430686070c1629740178d8100e6150c29d85410cc62ae455a8aaf0a36162427a4311860a18b4394872d0bf6177c322860d0c0e182c52e802f1b020c4429d832b156a1c6c54943118c8a183418880731cf50c46182862d0e52177c322860d0c0e29746c081e300e6174c195871515250c16316872d0bbe19143068607052a0c4418292dd00e6174c73d8ea122a61c540ec8e8f04ce46ea182c6450c5a1ca439685df0c1a181c3058a5d00e617ec01784b70bb20c147588eb70cc61a642458eb88bb339fc0388ddd0d32122c7404305862216bc3cb86450c5a1ca439685df0c1a181c3058a5d00e617ec01782951b020764700871b0bb2412c6d3922b1046471c63c90270022004c00387d5032202a408882671c524cf46d58ea5060a08445cd45d9896e17647464e0183b212dc7008e0b0bb32e9c2ec869909163a52705d04b10f6382c0a48e5e9c1710540a48e609c033b04746841510f63b3a3fac1d91d19198e75684151d5d176674584151d110c4631687290e5a17ec2ef86450c1a181c3058a5d005e011c18887150bb2150c0398e7b03b23a3c88091ba8bb3011c39686450a864b72188c3d5008e) (q (ReplayFast.packedGroup 6 0x191c77442d185a20ffe1e183c517fa3ba420885e30bd6191a1fcc37f0b2e1d521b3c36714010b4619282af0be2178c1e283c307921054168843504ee13d42c9867307fe3b52168c5e3078a0c9420a8ed9055e17c41e183c907f209dc27a85550b260b443398ed50e9628743b78a2a87f30c9426d82af07f2280221ac53d141e14cc500442f878a0f2440943ff93d2196c50943f98b660b441b3c76f14150c961e184110bc617ac76183c51d7e10743238ec4855f0f0c1e28e15064a0abc1b38415195a0b921e9c4231da50d9e19282af07860f1470a8cb105c90c961e183c51c2a32e419282e5878e0f241724325878a0f0c7618ed108263b72183c4b9115d0c0e25c88e085cb17342e58570855f0f141e182af1d7e106476042af883e1054767419b855e437a0ccc19903361df2169c975124634cc13e897c85a30f141e483fe855f02447ef42778b221b52124c83108c907a63a185b121c5065e0ee8eb281770c1c18140978bba179c33b404b9dd239ec0f28ea0808713dc81d84f8805b193450d8672805716343f44027805600b402180bb1b8e009c26c8f710bb236b404b81e91bfd009e021802d0176371c6fd802b1c16158c1ad83610ad2009c6ff82af0c5a18c4292831b0292052c6a88d2d0a5a32da013c043005a02ec6e38dfb004e3ddc0a58d2c804f010c01680bb1b8e37ec0158e0b08960aac0138e070bfa012c702869703d2065c70140bb805a010c6fd802b08960aac7058619004e156c2b482d310fe381c27c8d2d1ee2137c2ec8dad012e37fc2fe804b0d463812025c6350c6e18cc6f68e0f0096382204bc043012e00aa021c02b089602ec30c80430dda447a0dac7170a4902ee01580bb0c3221fc2ad856909f2010c88f40bb805602ec0218619223d02ee01581b5087632ac01581b5087210ec70580bb0c7632fc0f08ca2817700ac0da8439017506d639d802b00e6382c01382af19560d841ad862d0c620c6c2b185690a4a328c6678cb319760bbc2838c32832f1ddc6d640bba256112a04cc4090a49012e35f91c523061b5a016c4a70056382c30c856d0ac6067401680bb013232fc6538197093618dc0254197994e32fc31e804a8133129c04c802b008615b42b1885d093902ee01584a7012f025c705402d894e00ac705802d012f0abc1e9402d8056112c25385d91ee200b4026c6ed0e7500b601586190086156c2b487c8805700b401582af009900ae016802b009b32cc01a8069012e129c2b6856308b500ae04b84a708f2067405d81970056330c30985090c7a3a02025c1df194500ae02c81b504ee01340da824904ee38440ce87450e8e0f1470d86350bf2185c70f84db00b2025c013874300561aec34a8db70932090c4478d0f1b2a012c3ca4277878a025c25384790e8e1d140ce86130a1218f42fc86351b76077c6cc4249878a1d1c3a2819d1bce37a430986350bf106d63508096832f02ec1e28097094e11e4013874706ca1d141ad855b0ad2067470b8de304da184c2848cef0c7a17e46d9845f1b2218d470c827704922f7420481dd1c1a2f9c6e68535036a13d45f240bb812e02643568cbe813300d490f4097805a025c04c80bb032e37ca05dc60d055e32cc21f885b017637e204cc0970d5602620dac7450e820c9205dc0350cfe15b42b1920b0949026601680bb1bb637dc7118da9036a37cc04c86a31bf102666598b55040a09b4672802b036a37cc7118da9004e1a6c22c82e5102a1e4404c8d0502e6077c6c341b59c46184c6598da9087e216c3538df881770abc05d8197832e32fa05dc0bb1c46065c66140bb86ca0d6c05d81b5032e26fa0dac1df1946065e21a91aa81771ef42004097805a067423c8ded055e37fc04b8e030c26142431e8dad03be362a04bc02d1bda0abc6ff86b5012e371c0168ded055e0fe46ff4097805a37b41578dff012e362c03286971c0a223c3574097805a37b405d8e07012e377c0cb81b1243e32da0cbc2af1bfe18840cb85ff07760f1401387470ada1d141b385630ab606748b4887f0bf2382469686350d7e33dc3258e04817700b46f682af1bfe1d143a0819d0c2e3ddc31e80bb1b1607846e3409788f2025c67482d11c0606d431f8e0687f307a40f08dad196e488c6c542d18e8e1d045f441b59bbe118c3a586cf1bbe156c3a085691bf613d426d8c6c812f00b46f682af1bfe09b43558e02805b0fdc01684790ba2025c2178dff0c02381c0da8e0305a233a435783f70ada158c36942d1805a11e42e88097085e37fc1fb86011c0e06d430f8e030ada158c27e8fa505a2371c0f08d8b0d2e0fe470244fd88c6381c2ad87410ad234b427e84e1175e197463641b5804e09b430985091b5a07a40ef8cb71b8e362c01a921110fe06d4704867b1a59187e0168097085e37fc701861f0d6b1a5c702461f812e00b4701842f1bfe187c674822b0d5f1abc6d6461f812e00b42178dff07ee0d942b683530ac6020411e83f91b1607841db8dc68c0315b42b1861f1b5a142470186971c0a0fe46c581e10c0118fe30b81b9006a32da30fc1e90c0332dc8a28dc6885f00b41fb8c19012e00b430687470e8a067431585f9001e1d1c3a2862b085e01a465b4097805a11e43a38745033a18fc04b860d0c5610bc2fc800f10b21ac40348cc2812f18fc2e8802d08f21a6c3808e17012e1ad46d940978d36) (ReplayFast.packedGroup 6 0x1ec7a5845d1e9101ee23084632159008685f8f5108be42ba00ec53f1779005e41f882e801f07a42ec800f055e005c03d8192802f079400b400f879202c41e2801703d21764010800f003a0abc0c592db205a02a411a8509022214b41b387a10a7e03ec43385c90b461abc78643c583d217641e483c5094e47dc28241e5852e079203dc1e900f50f1e14a80da87870e6c1e14303865e449a168c39d052e43aa0f2c01706f63cec1e485eb073a07e46da4077a436172200bc1e90bb2079428482d1002e129c03b92db06060d9c29f857b07920f141e3876f11ce25bc4d3886d0bc617d2284c76f0a110c0e16889bb06064c4a2f1c59f23f9142603b891c88eb0dcc95943c3865e23120f2c2d10b3607941be80170be2178c010800f21fa19dc23a869702f10abe03b82ae84ef0e6464741e5a5b60574369859521c617c42f186750b721b520f1c89104ee078c0f281d720e509de35a81d925b1074e0ac873f07321f1200bc6e507920f141e181d304ee0f1400b83c323d6110a13bc27703d217643b7850885a307a416846e58be2178c33b81e907920f1437282d18bb201dc16846e5906e464236ac1e923220b42369c7410e8607a416846bf80e230ac74f46bb83ae079474846b5a0c2076c84246af93f2247404888e68d5b0cd43738c6a8cf704540bc460186f2180223cc53f08f1198e0dd82388ba302dc1428f64860717c42f183030ced14ce2d285c88a5b17643b788e713f2247450580fb062d084e1b98212891f009c1b28353052e08e21e4c3c5002e003c1e186630a5a14cc0f485d900ee198c29683c903d217642f885eb001e007434a82d1091e12f42e889f901520e741bf891d02860244505867b1ef61d9c29f80fb1e1919ee0f482d10ba2064a331c1e90ede1762299c06908850f260f485d90ede0f22296c1e90bb209dc284c07713b90f260f485d900ee239a183c29707910c0e2cb867480ef008400b80770b7a0eb433d857324be453c52e827d0ef61be40c5830325b6165c7bd801d001e02a401081110a12243c47e83071216168429c8d888a13141428489fd11aa27a407d92ee8a13168429c85c910ca211c2848127136a23044d7809108f114267c88f17174614b404888ce860701dc1d6867b0ae6497c2de914f04fa008400b877b03160624284800f0ee22714509830300d2168429c85f513420cd424892928a131dc448b4505895a14ca21ac57b0be90b4e1bc8246810b03e414e85051f1a075c7c54077810a169428485b90742432452e827d0df20b4c1ca8435118223548ab81230a72327486d854900ed0b4e2dc8a5d0df244041d0827d2192142404285a505a625f44ba90db0a7204941c888650b92152464e44358a1216943a185bf016e0e540c190db10ca064c05e84350ba2438c33185950b921dc45d940858b7e064c1be83a104fa250429c8021002e04ec0428127125e1c5489983331e76223c18f40858042003c3b8894d23b602144948115127603f47c942d387420dac88082d28d4712b454b46a1a56603ec7eb467b82be19ea34dc3ad04f9198e2bc857713e5192e07e86628beb1724427868a821304242e4443582ba16648714327872a304216ac1271b6108d62bd8577120901ee03d801d0be240b41018299046a0b54811832685ab33ac1c5815d0e820b2416a4327871605743a080210bea0aa416ac3af06d108d600b905f001e166c816829900d217ac0e8838b078a00841e192db23b604540bc847512ce110c8d9407ba0be33ac2cd838b02ba1d042ec85f10bd6178c0108017001e17d433b818b0c960b540bc807b046a1a6c96d8f3b0552442c1b483a1075e01a43508017001e01a42f585f10d2a442c0108139003a03341e287290a5610d445d8d65116e230419387fc886b0a5471c876f08691a869568295051622da34dd05f0716166c0bc823502ba137c1d7885289bf446c1dc42d5a0be17c42f186770c9633ac1c58171028600840078115222e0b5426f464b8716008400787d707624a6c3254697a3b6045233dc743257d192e0a181148c7f452442284e68c7b0edc738463b874209f2310c1231f1d187e1dc83550dda0b82306c38b02f1180619787928ac70de42b145ff8b2e4c4a2ecc04711b517463a0815d0b36438a2b1c29f183d14f614f832f0a6f0e6c18c453389722322296c0fb13c514261e28017078e007425385b9220245b227ec3a71ad111e607d8d8c85cb163442a41e983d213041e283c30886005c007806883d309dc4618021001e1e5c4e784790b9a07a43a080851a260b944e9898f02ba46144808117012203fc66941e9939e17c42f189d90ce6196c12881e91cc1137e6d1823689b716348e6449b852e43c223cc5af0b9e09dc0c88901001e005c03588c3003a16242c589d32532273c05480fb0122389222dc6f70e7510d64a980b7131110be0f281d720f50ffe2d6852687930e748b84277801e104400b806b04ed0c9620a841d1d890216372808484ef10442f585e3078a0f0c13b845a85a30abc9028a1c855f1dbc3b88a2a84ef09dc19282af078a10542118ed30e520b44372842f08690b461e28277064a10542118ed30e520abc29d8543078a0f245078a1d0a4a1dac2da8a2484ef0c9415785f10bc60f14168850107fe105429b843504ee02144f68673143a196c76a408587860f24042445b97fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6840d1837b17fe2f641b442b7873e0dfc87342b587e213da125c489189902162c484cd21ba1cac294400f849a179400681a1003e17dc0d18191031e043c00786f7010a0edc1da83b1056a0da43a182b71346264c4cf88f5124a0e642d582c31aea046c09185df13150216007801f001a0644087819f002a067404289930586092c0348e491c860764722424b801a00541d783b300d2092a042c00f003e00340c8810f049a005404283af076601a419180f90497067c0d081a3033a092c1b48ca706ce346a191c00d002a01a42f285f70dee007c087890712260b0c3688e56810b007c006810f002a01a4191890705860212191c00d002a01a407c8085833e06741968e731f5a075c7d5400f803e00340c8810f031e09340cf8015034610b409d8359001e23a44a4893d0b0e0c8c042892b066614da042c19f0652049c0424323876e0ed42ef82451255003e00f8015031e10b409d8191064618842f6800e8647237446888ab0b0e30441cc839111c61c5445e400f8322063c21683230b1218842d78797001e173a191c34b07361faa007c01f002a04ec0cf81a10036003c19186d88bdb0edc1da83b10bbe091415a88f90bda439c07c8d308fd70e341d7824511f227044db858718211b66006801500d6006c1d9837b0bbe029c57685ed02460ca472e45ed936e14ec4d4400f8be617b42f2800d002a17dc00d80a9001e00a496590e68c4316243f445df833e068c29b4359803e0054216813b0b1224944cb81250fd2003400a8359131910b62c485ad099a177c2e7842d09ed177e2d68015003e409c2ef82d8885b1794006804f085a3ca444083f086b301ac29d8e64863314d435042d58a6a0b52161c0fb01fa23d2126c19105861d042f985e5034206741bf8ced0f2e19dc11b824d07620ad487342ed8986173a161c00d0036029c81686d88577046c6e0424d801a06840ce801b01520edc11b4245915e0914195801f056a067c0d08015034609341b4839f073a04e449282c312e109361268741133e1d0c17689a2849b005400f8139124a048c6a542458656007c00688af021e0ad4126824521ce1d0c3a089190ed6244a122c29d033e005400f819d071a0e7c1ce83a1027223a4478891902b2048c924873f1f1e3fa47ea87bf05760ec43be82451fd50b0e09181c11fd109360d082b50346007c00688af021e0cac07c8d2906d209341cf8015003e04e47c781230742253a126c0f9003e0034457810f0656068415a81a31a520da41b7829d0bda17dc3ad824d063230f4831876d0f621ed486d87ef24920b0c367839f126e250c6bd87270e690936195801f001a22bc08780f91a4e068415a81a31a520da41c6836f02ae0a740a183590d9e1d542b9858d07a21ec486d889d0fee200c924839f071a067c7d58015003e04e44a18f8f073a168c17a824d12410d661b780f9053a0b0c66e87eb21b60e7c92489368633005400f839f027218844a442ed831e1db44cd42b5801a005400f815f02ba22bc087831902720d6415a89250246352468a814b1aa50ad600f801502be0c6409c8b3d033e067445b82b51a7e0bb46b048b79a3a0bb468a4359803e00540af8319027200340ae88af021e23e44c580f91a4a34540a48d2e86330d640af819f002a007c0d18318915f003400f81a3033a49fc16f48918346067486a898a911f05743a0838b21cd1bee4ac80f911d90c6618c86fb0635035614e91ae819f3e0c06780d51c792226049809115c50c266ee8a5f0cb6299a13dc29501b909d613d830904e9218642b922c90b30c9475f48578022001c05448558b66100c28548538e7a15fc402444f8b0a03ec1a783cd0f6e1ed4418883f08ce154427242018402113a422c7110d1e1bba08cc1190ec920862d280d2903b023c97f921c902f11341c5859b0ce21ecc0528d4d198a43ca40ad0ed10d5204e2018c788ec31c4c36d82330ec1128622684a0902316c452e44f589f2316427a480f899a46823b0c5b50ec10e5e2cd905f19d61e441cb47fd8b1a1fa626088548d1b4c2c0c0463f8b0203fc31f4687824a4a5a119c68d0d0e1422112c22504660da23ebc2f105da41aa177cff505de3f9a3e4c00d002a01a23e2c04711ad1ef62dc91548f2b224c8d047938bce0cc414f85e90bba17c23c8c38911de0c8487e86670a11046631990fd0c9a046238ac71519911e0632686350a1102861ee80a108f51dee1b0874106a6009c16e86f685b316b416c47778b4a287c2e44477807a11dc1fa86150eb1003e0078b628e9b003c59741f7801e07da38fc00f1b951c060078df08583003c16046dd801e1b72372c00f2635000e00780028dc3003c99246d5801e4c8a369c00f0dc10d2600783488d6b003c80e4685801e1a12357c00f250d1a5e007871e8c4f003c79845f9801e218208fc00f023d17d600786268613003c18445f1801e34422f5c00f1a15178e0078ce28bb3003c9174103801e040a2a5c00f230114b6007874c8233003c08c4509801e17e2011c00f0045137e1bc84de8a0b00dc1f743c981820c740e643c5878a197432d8b94878b306c32f8b9a85731d1c3a086070ce50ade01382b71ad635e415c8d1a856f45bc15b82bd1a510d9e0eb8ca2869f03ec0b442af8e82152c1b4423586ba0d3c16e4217805e191a0f4c1a7042d079600591a280f71b048af40218042) (ReplayFast.packedGroup 6 0x342fc41a3801a17d20cfc00d0645067600685ea814f00342f1406f801a1762011c00d1085007e006852c803700342844015801a008a007d1d90ea90036007800d0e82067c00a819d00360e6c1d791eb014e0cac45e400f833e007c1bd82af001e0abc0cf819d002a47ac053801f06f60ee41cd8bff0cb200940d1832b00de2702157c19f003e0dec5ff8659004a068c2f885f68343051c72d419d833e06840ce91ad003d067e1db83b5033e003c3e2419f833e0abc2f9419f833e06741db83b503461f244ab45f78f8a17ce3b8876f144d003e0c888af001d17c619a800e814f029c74c41038dba040a1f5c4cd236a36e4293420b89da0fac10545ed899a16cc20581b48207165408190dc8ac3208c643455f852e35ba241c37f00050c762cb8758862b06b438f430f862a0c3c1b441d1833a008c0ff854b09060742153c70f054e0c721ecc5610abe45648f383d8899f133c2fd45e5805e2b322e8c87310c6149a29bc38b184d04fe0058007027d10f620187ca85870cc416144218e8a1dea112c027044902862cc80a0869f16041a7427188424a120b9c17304e1045e2c4811688770dec952442d87360c0a1d3c5970cd50d663348d6c867b009c64f430d871e0c32156c33d05590d2e1c78efa86470e8c2f842f5870e1c8a177c3831d550b0e1d186e0856f16cc35a42718c6e313a033c0c700cd09361d38696848f0dfc1d081198232453a122cc9d03af1be43f241a38342068c3a183a106d102be3a0925a814f067c0ce8e7303ae3a1a00dc2c3003d00363a0800d00360abc161401b8036093412383b104e2011c25c8081014e1dbc1468245129d029e1ce876f130d006e1d0800d071202bc12682b6801b003400d82ef014e223c1d8801e85df0934123827107620ade4478192855f06840d1837f07620aba159c5a519f90ac6201879485073cdc3588f3c84e306840ce837f046e007a123c15f0e820ada122c821016e1e1a0e1c0f9065a3f82002c1c103860012108c3a525f9083e8be85ce840f132431f41e383b6328a0e9c713101d05be2d29156815f057c05741178b5a173a066c08f02cd02be3a183ad21cd00a62cd860c803f007c19a80af00520d2c1cd8245019a068c0ce82df0dda003400a819100d20a5429b88cb0a7e235a066c029073e0e6c00f834b0346067419a82df05ba045c057819f019a1ca40f14117802a441a066c0cd022e0bbc7f5411785ea1f5c83040cda1161f5c7fa40af8052007c1cd83a1138e0aac1a58335112227043b689bd032222ba00fc0af003d01be4e3876d1379007e014839f003e0e74490891f124a0e6c066892a803f01bc00f40cd833e067414181c1034e402a00fc02907420e744b5839b138e0e7c00a801f0272048c4c38015003603342e888e280df01bc014839d022e00a400a839f073a006c066800d02de01a40e9819f033a0a0c0e08e39201602dc0d388b883a7003400a8069033e4a2c459416f80520e7400a801b073e03341cd800d003e06744ad89c1131622f40f9828525b60db405b81d31ede04541588f5c822f25541cd839d12e625c439f8159073e005400f81390246045c3df8dc0822f0e6c1ce897306520a741b6838d0fda1df467d83af1fd501be014839d07360e841cf838d00de02bc4b48a27133e25244e08211130502be0578029073a0e6c1d0838d0e7a045c0ac85a502de268c4b589c7130e0dc40f9829d0efa1efc8ab416f8eda02ba08bc0af00520e841cf876d129d02be0078029073a0e6c1d0839f071a25945108943137a25fc108899a80df1b3c675800d003600a41a587550b2e02bc2b9801f25b6045c1ce839b07420e7c1c6820f00de268c4e3894f130e27d448c8a0706da0a740ac81f302de025407f87b119aa200a037c01f001a045c10389251316264447a809500de34da103c73f06da081c499893712562484474816f053a07cc966420786da1cfc0ac8207120e25e44d889df03e61f4a103c15906da1cfc0ce820712e626ac47c81f302de025407f87b105663c0a103c15906da1cfc0ce829d042223c44bb914901fe02543d88f03040e3c12108c29d02b21cfc92887bf2491083e014839b07420e7c4b58959123e256c4b088ed229201be94687b0805301bc01487410e86003c107896912d61db44b2420f805201bc00787410e86083c513876f1431083e014806f0e8606743b589a3034e359c14788e280df00a41a98246805300340d080150346006c037837f111e0da401280290cb244dc057420d887613ea037c06f034200540d183b3042101be191806f12d20de4007877112c901be106832306b2067c0ce81e306fa1964107806f087a10fc138865d0cbe27ba037c00d002a01ba108c36902ba00a4107c00d0036029a106c35906460ecc1bc820d085a2562106c37d001a006c10780a70419083e0ce8211041e39c2106c19f033a38a41068e7303ba3c72191c1a103460c8c1b44537833e06745c54359804a439c1ac853683bf077c73e45dfa02a077c82a45378f920de445c842d87660df41bc842d065a3a62216c19f033a10b473981dd1cdd10b600f800d021e067c0d381d70df639121b3c89903550d6601290e706fa0de41ac87c9003e0034087819f033a0a3c37d8e4303ae39121acc5f30bca19d40cf819d204a41a41d981d9210d0c8e00680150036057405380288587)) (q (ReplayFast.packedGroup 6 0x16040ab83bb07820ef428883d910921cf441e8a290df6138a213c42902da060c1e083bd0322066c50a89db031e254447285a9024a14ec288884d105212dc213419b803e060c0c7846712621e1c4a588b10b0e12dc0cd87ea892f0f041de86b488cf204437c801f02da060c1e084671422200c0928c9d072a44044c24467a2a605b40c1846713aa243446985870d2625ec25b80b7051a113c0cd886d24fa26e44f3896301020934337888088cf204437c85a90e7a05641e083bd077e049428c884910a220143e385870f0110a621487870732125c214846702da060c09281810f821e1438081910fd9125e214816d0e3d119e0b685a70b5624340c5893e885305b40c1842913f627443e28759031e24e2214d2db02ca063c21487970ef910a60ab84290fd61cfc0b683c1077e16ac1cc88050f7e1e5c2e8442982ae1cfc1e083bf0852169c40285530f7e1eec13b894b21be22c2214c73f02da060c4ea893f0852234a00bc57d08ce005c272444f871e048c05b87d2885312ac2d58585089d05b63d685ad03060f041df863b032210a425385cf022e15cc2c6818f092e055c0b688b111ca233446f85ab0e7e4964668416d895624c44eb89db217616ac1cc837702d9125e3c888fe885318ec3d683bb07820efc214818f115a22c447281570b0a16ac39f88071056119432c8ced0ed6237a214c63b0f5a063c214444f87760f041df81570122125a214c7d719da19640c183bb077a0efc22789db123616140488465105e20cc41387a308521ae406e444f8fae33b432c845903060eec22788ff25b6344c5828909022623dc2a080fd1f89113e39f8157012215fc2d592db127224c43ca844e8faf11641dd83c1077e1df43eb89151452252c0ab80910e7e16ac24b47d78ed6246c0cdc3bb077e066a3d6c5ad03060f041df818f03221e5c4e68903126a055c3d68123135a210c3928557099a27dc2e789e10e7e16ac25385410b021f5a421c797031e24d43d68123135a046c2d690488f5b1e5c0c789350322060c4e685ad0f5a210c31d89f690871cfc2d583991b821e4c3e185731052173c25384268f5b15044f0863b25b627dc3be873f0f59203e07e8e4e8efb1df448a858513e10f661e083bd07b120262d691b49007284429d89d68fdb243429d88fe8fd71e5c49a47d7901220a421347d39f36036a3e4c53513a91f162a0853b13f51e562a089308f2312ac45646b58d6a3dd2213c3bb077a109a3c6c3ef07da001c640459f8f1a1392274c58d0b9d11ae14f92528307063c0c143d98d6a2124288418387b2060c45843d989820f640c187870b62060c1dd83bf09d2161c0c785cf0b1624d404890df0f6e20c432d846a89d3007c0c184e887b313040c187fd07b213a60c7894a87b31e440c7818312a213a449c85890b9e0ddc2c381570e7a0f041df859f100e1ec41ec90df126913a60c1858702ae1cf41dd83c1077e334407d87b10f6a201c41f859f0b4e13a449f86cf0da2100c49392c1066a1fa439a873b0aae21cc41b871b005e149c2f187d08f23060c3c3c18f032223aa0c1c7fd03051c8e2d58399191e14d43c845d1991e279a24bc49708cd15fe1e083bf0b0a02447914183898217440c187230c4206442bf8a1513f6243466887b121b644044bd8715072a26e4091817d016e234a2bfc73d02b20f041df85a9024a15fc50489090b0e201c3c987b107221c543ca457f8b5205641e083bf0a6a214c3c341838ba21c8c39e815907820efc2d58183024a18844fd857f100e1ec4668890d0b1e1fa20c1c5ab07321c8c39e81830f251746391873d0b5a173c2ab8573080631e408d85d10f5b0e642d587928ba317442d685cf080621cc059855718f2046c8d0858f022e1c8c504891b19a21c6c3d889c921b60e440be45d18b5a17423cac8fb19a226ca3c9c15907820efc2a987c703011c8e3918a110b5a13042e781170b16163c50189f1122a237c07d857307760efc04883170f6e20c425884668e471fa42d485730b12280c29a87010e4621223c8c7c10f0a1c023c3c8490e011e0645680d311e61a4c8df47138e2646822e8c40309821fa488087250aae1742176c58b05d9060e2b987e882db05641e083bf0aa61f1c3dd818301a205b23bec5870b06240a3bdc3c1077a04a428888510f8e34ca3b0c0fb09c91d662d4870110a21f1c13b47238b521c0442887c702b21ad41a18c8e8e3f0644486470187820ef409285108df71b3c01546e58b6e409a370c32d02a91b761bc917a8bbf0a4c04792bb19f110be21785de8db3061c55c46d782a61eb406e46d58122034c05b828d0f0d1b4e1e8927b01a91ad61df83c1100900e601c9089022111be2378b048d5f168c2d28b808d2f0e841bf859702311a1619a92db022519ae3358c650ee2319a33aceb303b239ea335c76f0ed6318a31fc5af097e477a31bc051113d189e31380f901fa2c32313caf301f6303212fc64d04bd17f6307864f0035040e2fe86d6801b00340814483801a120a08cc00d0231091e00682468c1b00343c04233801a08ca2fcc00d0f210e5e00683968bef00343b045f5801a1e4a2f9c00d0e010b0600682c08be3003436e45eb801a1b92001c00d00050b0e00682c28bc7003436a45d9801a1b4a1a4c00d06910ade00682b68a5b00343424509801a1aba126c00d04990c8e0068626855f) (ReplayFast.packedGroup 6 0xa741788cdc855b2adc3b58ab5077e08540c78a5107324b6c5558d13150245243d8889d0b561a0c3af86f921b60d1c14087e10b1a0e243aa86cf06660e6c156832d19b90d1e55b876b156a0efc0c78a510b56408c1a3421594c62adc3b58ab5077e16346898a81078228ec148821487b703cc07c80fb15022aac19a861e878306441dfc3c1156e0e841df8ab507b610a619083e78b720eea1edca6307822adc1a183db14760f0455b83bf156a084c1608aa287b70f0455b83bf04922ad21e0c76f15650efe3b88ab2877b1fe48ab43bb8eca1c2c29643a7866a4c521a3d157151d0d0e8808a70858b166c33887b3089a205c052805f09e6120210ac37f06de4b6c8c887551556196436780ff2292069c3db87b50fba1fbc162821485e706bc1ed424d871240b41f68b050c2a1d4a0cdc61507d902ae376931e802f005c05582f3049a1dc451440e98dda158a055c01701d21ed43dd883f01564b6c50482f3074e066a055c0ab05e615ec0ab83c1077e1cfc2d1855281d34b6c00b82f301d21dbc50440e9802e02ac179857b07760efc8a480e9134a26ec19a93130dce19642cb89f719f225b41908667095a1194417883f033614c439a83d91429066e05582f301f60d0a074c2f30a7e02ac17985a302ae1cfc07d819a802f18ec179877101560e841de834725b627ec07483e7262626ec19a86e71b9e15542cb80a70c26279c19082e3095a258c0798095002d03a61798771077a03a41a343bd85e61dc429c83bc81d34b6c0744427874216e43de852d0bca1d921dec429084e0bcc1de84ad087a252c3bd836b138510f61b582c1126a1dec4d643bd884e075c1de442993961be421382f3085210f423383bd0972237a233c53905e50ef605582f30af60f041de8a050a1d10f63ad80ab05e615ec1e083bd02fe4b6c1d3850f0f0a21a42e484b9095a231a214c75b01560bcc2bd834702fe4b6c1d389e713f612b407d85c923620d0a213c2f3015616842d283470c7624fc1d6817f0f7a440429689e712f60c84109896287cf27ec4cc82f30156452407f87b5107e0d0a1ecc7170e1a006a17dc3890285074e1f283e704660bec28484a10ed1060e201844d097a34aa0b6c08101e600a2055c16d0156060a0acc5b700de0622055c0ab02b2150c29f853911fe242448684cd0ede1c4c48d40ab82b2074c05585c30a8614fc4e880e90b461cfc0c5893907321e4c08d8123087a26ca074c53f0a7227ea055c1d302b202ac29f8a08815705643b881d307b216e42cd874102ba0b04675905f116a17e436d86e30bfa17dc2b884d70032002c07480ab00510f665148a030a620d1a0e9c77102b20f648f88a290a8614e44eb81d314210f663b8815923e210a41ec853914210f661cc85a30e7e150c4eb85c30f26046c091843d13850e9e29f8539141218ec4fd434387760f042ba84e482b30564126c76f05e509262cd83a682b30d0c0ac816d049209341a387710c7628321a3c63b142109360ac8343049228a40b68771144509261c5816d07760f0467581430d9e09245118a090aea138c41e886711ca12e40c5853312a109261c58143049205b423383470aea09342138a0c868f33ac82f860f0bee33ac36783c107760e2c0a1846709c620f443387cf02da28341ec834688cf27844fd84278b6a1a5a1eccceb20be183c25c85f711a50d1e299893e84930e2c0b683bb07820efc22c905f19d6050c32c86cf049a0f641a38a0d049227ea1ecc459049a05b41dd83c1077e288c504824989c612b41248840868f183c2fb434382da24440ac890d0c761dbc48d424d82da09344ff857d13d509362ba857713c1066e1dd83c1077e15d42cf415983360bcc0ac8125024e093448488eb11f64b6c48a925f0eda246a126c19b05e609340ac42fb85f617ea126c12506850566179819b02b209341a1c18b12724b6c3b8894a85f71344157424d82b22424475824d05f50d062c9824685f70d0c48d85bd077a0f042d0851110a2200496d925f14ba245447d86f90e7a125c1a0834706560bea1a1d2db0eda2452126c57925b624520bfc5bd0d2d05661de83c10b42144442887c7109a20a40ac81811a6637041a183d90ae615dc2bc817f1236240c160891482ff37040bf8a0913c20b04501417f83020e546e0817f049a4b6c514424d81660eec1de824d0f4a0e9c4c289f113ae16e488143a78b72091a126c37d118e22fc46f83a704990e161c5859b08ee00a4020860307ea184429b419b83360bce0b6818283371dbc0cd8427123605b448885750b42066c47583bb07820ef44e586f90a1e21243c2883d10d213942e480fd11ee119c48a838505e612b4481446782da1dc44884427884e10a40c5816d0ee22512214c18b12950bf60e082fc884f109c214818b12a110a62ba85a107760f041de8ceb20be1f3c367860f09c620ec4238511024e0934496442782da288c3e78944833705b41e083bf02b216a4092870110a21e143e381810686202c2ba8183808e23620b6c16d084e06440cd818308521e1c48687231235060e21384d902da060c3e287c88853066c0c7846708522542233c4270b02055c23383bb07820efc39f880710761d82214c467033605b450a81250851119e0cd816d08ce16ac2d48a1488cf066c0c7816d127e169c4a8419b8322066a00bc3bb07820efc00b4429884e))) (q (q (ReplayFast.packedGroup 6 0x1a52377d1250066111235ac6430c8a006a340c4d30a510996132881a8ce30aa485a466da47a0d62324c4cd0be20f641f2c3e51b7911462a584508c3f4b0400d4611a3de111483c4605813e17de01980288137045400a809b005116d60fe823e8afb026c2be45518aea15422bfc5750aee2dca2a8c57718dd14de3b783db8ee22e321eac54b06d10b163b78771157908ce11b823b0c0e3f3a101c2c5000a4b6c0f885bf205a113c00c83d520460a0411982030ede31fc95d834e87ab001416292db03e240b400c83d50b7e080c3b78c7f189603ec29f834f06563f5a1eac5bf003208ca162c00504c70c8408c4203a29608cc04882c4839b004c0038114803306440f88047097207c414a800503e206440238019005202040c592db039a341c2da86fd10d50736124800482330e841f34019823200640b88191031600142cd815d03e24b6c8ed804719d60f5414a86230406073475042038db64644307837f1eee011c96d8741076e080c332848307b6181413181cd0b850f6e0ce819f0392039c18f81e50229080e36780471a0e1964079844f040615fc433882d107a0b142cf83db012611a42a8853f09cd0f5614b81f905e9046600c839d000a166c08c40198322062c00281f100320e841cd804725b612e468383d50a6e436c43285b58b3e15d429f85c88b3f1dbc63f42038afe17240e6c76f0a7e31fa00cc18b000a07342cf859b02ba0dfc3a092db23b64644241824f19d6199400c81150012079410183690d8a0ccc2da40198032039c7b6459f83e206440e680050b3604640c5804707aa0f6c16282b30b3d0b163b78c74839b001416281cc8ba344f437045c38cea3a3a2cfc76f17f507360c580050b3605743a081f125b6476c8c883210bf233ac333859f022a445c00381e500660a542e1837f0772408c39781cc8b870edc3a786c50b6b067494a831e8b3f00140f8866706fe1d0400980e70e9e08941dc90230e5e47fc14a81cd839a4ab208cc37f0b7204620d1c1a30ddd15fe2ba857718d115f604f80148a670aa462380288a5b1c2c2ec42198126197c10c4519865a054a268c66d0cce006a1ddc5e503450bce2dc83bb0eca00bc33786eb05e5133e39a8da70e75125e301844883a71d0c2de85fb09a2133c1d681d286971dbc59642578382095c1a5867f0df2363a119c233165908a610f822906d11206240809301222b72240cbb1011e2c6223bc771008d113e25c91bc84671dbc5944005846600140f8844f0a322e1424b8b2b05122fe48808c8b09020a3c5e0444f800a31cc14581f10a322e142278bf9073a11dc6458497165616142408bc123ea1edc3cf84b11a01120621d83a7066630a42818c4888ef064423b8b2a889f113c64584811145113e1d08191089e2caa240c7bf0f861e843cf8191165602441a792b718fa188462f4477889e44045fc444f812202dc43b80b70f321e6c89087a1067219221c4c745225908ce3cb828a802f005c3c1408383f617aa002c49705161e5c002844f0a32020c880847681173d1c0a48f50810707c488090df0f6e20c43d890db0122161c258876b0aa62e1c2a7915718960ccc21d85df178500160f8844f051614640028477012212043b58388800b005c0f885b122a6432433f823313ca2f9c5ba8c3b051a0e5405b812302fa1efc3e187a10fce34844ca906304ae09643408083011603d400242338b6245548a9823303e2437c3db88310f621fdc86d80910b0e204437c85b1219207c429685330a6e153c2a9c65b251d14de069915717ad14ce5a28b6116a60e3c194829d203514b6408802f066a1bac39d44778ed631d2227c28b03e21dac59685b108ee2c640c78acb089e14b223bc5b121922c0c0c78acb08ee14b68808aea889f43242508b03089e2c3a28cc18f0515143e1c8812309c703ec6ba44a18b16130c8e6449783220a2a1c4cc7509622fec63a828d0b06196c1c444818ed62e1a227c28d096e113a23bc28d0962113a1c4c0b701b21e643cd90db105a3f8c069428b85160e221d3c297074d119e1478dfc835f07542de915514ba0e7c19a852d005e11947d181af1bde2672232c39f087b0a64169428b8ee20a2a1edc76f17850a2e1ed910105160f6c0c58bf924be31242de8a5d0df22cac21e8c290d160ca414e87b10fee1f8a21ec0b124be07546248bf903e212e41cf833503820cac8c5906f04823dea1edc76f19150f563b78b8687831dc4645428b85160e2602381f085170a2c1c487712202322a1c4c1f10ee20e221dfc821016e0e540f987c30fce4a0c12c4389970a2fe41a3c5a5068712e417842f782461dda178c0b7072a0a2464c42ad83820bda145c3d503e108561e18c89085907c61df82ad042a0d0c1df821507421c54547824324c6070419581f1076e08541df88110e2a2a3c0c78a5105ce3d8a0f8c215068e0a2c1df8715151e07041d0837b0486498c1c788110e860b4c17883db1afa3ea40f8888c868f0efc10a8715151e0e3c1218a6303e60a64178c3bf042a007c55a83770b0e055c39e83a10e2a2a3c1698a81053a1ee41e84215877e0854156c1911475085655b876b156a0efc10a8d1315024b6c55591490f62436c1a382ad052e29c2156cab70ed62ad41df8215031e294496d8aab1a262a048a487b121b6370444e85ab073216341c487550d9e1a0c3af82ad151e) (ReplayFast.packedGroup 6 0x3e041d3815d0c760dec2df83b1017e01b40fb81710f720b3c38d8717103e1cec32286b503fa114c37e85b51ab2225c1ad41f796624b5c0ae8fa307ea07dc02d8863231e1c6c3ca817883ef3e8c0ae8cff102649bc1ec8557216a05e4115823105c607dc394830a80db02cc3ef85bf098a1a8c5e3806d04ba3b0406d879f10d617242d185a50d5e19b41e68b70817f18ec1d88281001a4b5c3ef818b074e057405f8221094e0a9c04080dd0f361e7c416886b06ca17242a785a30b4a19b42a98b8c86cb14fc15b435b856e14fc2e142a7880616cc00683351f0205741bd85bf054e1ee4167873b0d6a07f412f86fd047d0a9e31d815d001a0e9c19a818b080616cc96b8f8106f63e8c0bc85570ab649d48d08813036a00b438d874d0b6a46941669173056e14fc759832b1b2e1dbc6284221880616cc110400d801a029402f82b1054d0ade3b8876f19090ac61bd8612854f0dec0ae800d014a0ac402f818b022a0a9a158c5650bda0ac2153c63b001a017c2cc80a502ba215415382b700e6215417fc25d15d90ade42a83b7099d0ac63a28365004e11fc11f42a7889a16cc79286c323e611fc33785ed0ded096e42a844d0b6611ec24e90d90ad2102c3f04087899a0dec1d7872b010e1e8a02ec7710ede0a34600400d86f6017479d818b0b66057400680bf0806096c0fc839d08761ecc8d08813036a1cb48d291731b6a1244223425b8b6602fc201800d0c7601740c5837b1e76218c5988cff1026409c40f867b231e014c06784a704b62e2c2e0853f0f4a0bc43b78b80819f111c221802f07e902fe31d85bf098a1a8c032c07304ba3b72006c37b00ba3cec2d9815d0b7e0194262800d03f20e7418387b30ac2204a006c5b30b7e019426284032582057431d80bf099a16542f690270fc209842298455001a1ad430f805507be111205fc5b30b7e0194262840300ba057431d837b019e0ee41ab81c7013e05dc05f87d5005a465433140bf86f60ee41ad85b308064b040da88130ae2450c229825b0d6a187c05f8daa838f0a9c11e825f0ce5033e2d985bf00ca131420192c106f6017479d818b02ba18ec1d781c7013e033c26a91750faa15f485a919500261ad41fa83d90c21033e91485bf098a100c8d088130e5a45cc12d80cf0a7e2602067c7a505124ab2032c05d031616cc0ae863b00ca033c201822185621f2424f88930e2e1f82032c37b1e7616cc0fc839d060e1ecc916856100ca48e2067c6a30c7601741bd80cf07720d5c110809f02e20974847909d1f8e21d40a2806b00aa400212ec5bf0a8619aa110c2a7047a00b433985ef056d033e351805d06f63cec9148073019e1afc17f825d0ef101762df805d098a100c14b815d0c760dec0c583b1076e1f1403d87d10a96218c11087e28f8b100c2d984cd204e46840f687c48fa3100c2d9815d00f6071c11081770f6631e40da91a10fc207b4130856d045d071e2d98403258205740e38179039a3e2488390b518f249bc34a87d4838f100c2d9855724ea06d40e391a080bb1f44110829702ba0dec0c583b1076e1f5c8c7840d00ba016c40d87e38f6631e23ebc7d102ee0edc1d8822b04420a5c2d9815d0c760dec3e9871b0e2e1ecc3f0849f08061f5a3f0d23d0d291f5e8dd80731b4e26723e8c7d7052e0dec0c583b1076e152e0ae854b099a165429281790e3643e43e2c5e50f89152e59886c902ba045433d81790ab6149438d81210fa20da463c840d0a95149639a87390c1214923ebc3b707620a5c0ae863b06f61f4c38d87170e1a46ec0e382b71fb600bc2f281790e76188c7bb899c8fa71cd439c82b10c12191c31585e9056d065e0cb8e8e8f93155c2018813234221cc38d87d08f2b156c25d87950fa11f1e1ec87388eaf16640529247194a489c33482230eae0f6435a87388f2b449c4a38794859f1bac16787c5a16a0f623dcc5b31f021cd439c86eb059e149485a856700361ad4205862b254514962d987390a4a468420586468c2707e414b843b05d708dc153887e80f71c6c03d41158d922cc408a42a7847a184c11b407b8e6a1ce430486f70bd201ec6fa82a684df1b0c17541c78b6a46541378694826f071c09b881a8f6715a48ba83688f5b1dc45a444d389a645d485a801a8f4b1dc45f940138026015402c852b0f470f6409090b48f2b04bc2a5830e8f27027c59880ce8f230a7407c92a08f17168c2e8c0fd0a7e17442e4478788463b0217bc53f05ed0afe29f80fd0b920afc3c5886e8baf13342eb432388a20c8a3c1c137025e02723c0d1a50ecd1df626889ba8deb100c64943e58dea0f923bdc4cd0a4a018c8da466d8ede2de2324c0fb18dd02662b985b702be2c8c5a384cd263e19b432480990be1192638b864889c33ec4270908c8ed317a42ee87170dee1cc23b2c03b230d1d8651a8a99229229ea3afc76f1561186e3b78a9e855f0abc04e445182c24c321f4c3e90362186a04ec451013a00523acc3fb147203e453f47579e5e410c11f4723888e110c30583f48e3f07f411e47138b361c5c2fc46058c0a45ca235c33108d51c2e29f8ab08977155c25d447f8cde19a400d445188a2005212dc25b0896111223dc47b0eae11fa380d07d0e991bf6013927684e33b7c1388ec08b6b1a5401685b480df04cc037854b00fd124e15784d5092631e233dc55709aa19ea338d10f0ce2)) (q (ReplayFast.packedGroup 6 0x48ac0068685066a40b496d863b0b7e057c1cf80f1098a468404c85570f6645d48c88225044e04b43b78120825b10bc810906503b64242090cbbb0a7e309463782950ee903c60af80f10bf204840c284ba80931c3402441218b6606247ed812d0ce103c62d9926f0816061444981b481871c1c6b8406586f6008c03280a38b7e003498140878b7e19aa033c3690f6604842944065801a16fc0c985b300ca0dec0118f3b24560cd431d815f073e019c20180a3099a409c8d0812d030a1e8c043919524e9028e032802306f63cec9158067097a0e7c0af85b3066a003431d85bf022616740ba8487030a031c0618cff01e20054395872d01461e8a0bac335001a044c2d9802306f63cec915806500ce100c96084bd073e057c31d85bf031204b409982a9216a1ad43b486950c3e09842b691ef02ea1cac051c1b107c60adc29f842f09c2424a033c39f0c7616fc262807300ce028c2d98491091a06141ac92c124de4504295847f00360abc395872d07d1028e2d98189025a0abc05182fe80cb008c00685bf00ca064c201833506f63cec1cf81ce80cb18ec25c8064839f073c3968098839f110422380372495012638b872b009105ce33386b482d30f642f88734822b01c43fa8eb0821b1dc45f5407b80f6170c08681d91c8a1374744410d9cea1374721407b80f619d475684dd1c9101ee838807b1f55036e38b82168133191432191a10ad6134a03dc4dd20d901be01b8cc0808b0b341b4402380460034926402386f6057c2db839f076e01140168022809313443a9402d88064b0401686430bf213442ab87530e521492016c3210e721cec38d871707b21b9c85a84d303da204a011c00d008a02641cf837b076e16dc0af82810b7e100c96080230d6a1d1c22990b5009201ec01684cd0f8a1b9405c8565247e1bb4150811b022a21cc12f84a70872043427d806f01e60b2c0408ba701ba1e6c3ce87a10f5605a40a6832b15fe196c583407b88a607f4925843f006200d47b58d58805b16dc02284032582008c35a874702be00b425e8855235206141ee88130aae124a016c5b7008a008c20192c10d6a114c024837b073e057c85a87470c8a0edc006863b0b7e1674228857100f61c6c3d1851f0a1206b4016407b8b6e100c960873519fe1bdc09a82cd005b170c29f802d23161dc4622404982e6407c0244023808a0edc1cf815f06f61cec01186ed0f89008e0228403001a0edc011839f249600dc22084a70e761b3c39c8c710e360264140863b00f602cc0c280db10261e6c3cf84c7107a21ac15b853f1032139c2e4832b01f6168c584407b801a0edc0228023073e0dec925803500621ce438b863b080600dc22084bd0b6a1cec367871b0b6e4b0425284530bfa187c64187710ede32146288c2f16660cac97040238e7231c438b873b080616dc0af8445088e008c25e874708a613ac7b8899c808b0e7c1bd83b70b7e011481684c5064201ec6d386470fa60614937407b86421d042db815f0e721cec88c871b0e2e0f6437384d103fa42d426981ef0cae07b424c8c78808b01cc1db839f02be0dec02284cd0bda149491f81cf1b4e179439d86ed0f46002c0dd899c808b0edc1cf804508d601ea022c3b7001a18ec2df922b008a061493781dd03bf369c32386090e690776039825d1d663ba40f08e8e808b01cc1cf85b7031201146d387350fa6149430484c510b614746f04045873e16dc0c4922b00ce057c31d87390e2e148c28f80450ab615b43f084a4808b0e7c2db81890e72147c291871722321cec0af837b008a1bac3a682cf07b20b34229825f0ae2127468684730b39011688c873b0e720e7c2db8189025a057c089809d024205d40d88615045e01120e6d2c30abd071e14b81f906f640cc24d41978bba1e3a0bac37b073e0f3c09682a907a905c62f48646822b06140c940eb911614aa04dc6e90569003600692db205a33ac2cd838520be1c4c36d85f90cce026c35a8409088a1814295409b801a0dec04d8f3b19d61b6c389905f205a476c0c5815d022a07e41ce80af0f660aa42d980eb0a51045603986a30b7e1314915879320521afa04dc00d20be199c2cd85f919d61b6c81691db25b61d040ae83b10e9e08c401481cd01ce026c08a86b508121bba08ac00d23b64b6c82f8231005240b40c58297022a0edc38985bf098a1f4a084c5a50212208204ed11908b5017695686bb03be39ba016cbf30eda2fd2006c02d00be00342cc80a5066a0dec02e82d31bca0d5c83e8d45046e19a495883d90e6901b63b88c5080bb00340168e1d066a4b5c7c0837b00ba12f43ab405d805a0ec4006805f020218ec70e833503164b5c1d3815d06f601cc02e871b0786449c3c1901f04d60c3c655833d03ce32fa02ec06d094e0974140805f01e6062c02e80b3056e15d406d879d0f3e1eac43581550b920cac2d185a516cd01b62cc80a5248e410c913405d80e6113402f8599014a057412d809d23a6465442d9039223e47cc116899c805b003496b8335074e18ec1bd85b300da0b4c300835703ba100c915805d02e205d411e81c705ea00b4431873b0dea10fc0cb405d8c7600341d392d7066a01b430082d306aa4784915819722e60d9402e8fb1210605147f74197856e14fc0cb8ea083bb16fc26286a300e6481c05fce9f1d620774746406d8502003496b83350316) (q (ReplayFast.packedGroup 6 0x197c7a841f5880617b41f085f1088a47fc27d41ef994204d4811833304c900762bb876f0039076631d82c5001a0afc0498679015a197c7a641218a461cc200ec23715c62ef400e823080db17b42f8406582124704032800d0b7e14dc96d911300da085c049876f03522d62036c577148612bc16b4065821244040f784af0b4a00342bb85bf00da4b6c88981d90ede197c04984af1a020484032853f184907663b78077977a17445ce406d83de12bc2d2800d057e01dc68085a50f32436c8ab876f00d901de00682bf012619e42578577021216fc38d833305fe07d41408d0100ee1e6c04387a1112a33e439a87390d9e19143218cf104e205741be81d906c6006a15fc5bf0ede0baa0f7c5a5095a003408482c506fe1d041ce857703de49340ae905f19d6476c04b86e30db6047c7c4853283df00341838109058a0dfc96d8741073a16fc38d8333204607d405e81ef06d20a6c3b78a8715620db40d3832d057d0c1e3b78a6885ff44bc79d42d796862cd43c58b3a856b28b404a8a42856728cc0498ad485230cc427842718ede2cca135c5a5056909861e88cf91735097614883108133048c1c8809884b70cbc0e741098c76042412d876f17d9096e08485bf0aee096c96d876f17ea12b429f800d14ee2e4412580930cbe0a4c578806501b2417c67580b3012e183c36d85fd23a2098212dc10904431dbc0f4c77118010486049828f1a023e140f441098212171412e825b25b6062c090822084bb04242e28547168e062c12e82f1167d042631d8108849712bc048823181f603c41a7854f0a9a1edc3da8831107e11a413584e6821300343b7824b04622aa45db84b902124b6c138410983e60a140848b7903162c7c8fa80c90f6a1e8432c883f10ce46446c085c90b261b3c2a68c6f0c92139a118c2310ede092c006809f05ae024c15992db0b7e0bfc0c5905f19d6197c5c080970db614fc1cb85fd00ca1934964887685ff1dbc125809f04624b6c16b821301262eec32f82f580ca340216bd2db001a0a3404f801d02122d0c0c58ae3046e0b5c06e42318ede027c1258741001a08c40ae859b0316417c67592db23b6323404b86cf0db61d7c3858a870b6617242fe80fd10ce4af42b842d78f3601943d08659069e46442c98bbc84971dbc167800d0ede16fc16282d707b60bac109847704950bae23b8bc885af0acc3b88bc884d7196413542cf8ee231ea166c53f06560dcc35042cb82f6493215ac53f0c9501de2a18077256d0abe38b8732854f0cac17e407d80fa433c6b9425b84b62d1a138c53f18dd09ae3678d8084bf0f445ca425d8afe4b6c452425ba5b62e92125c18b166508f60498b828473196c32f8b40846f2224520809514d108c6520821314d1079e1c381e684330a4c10c422f8b06154a042c5ad0109004e8878012844f0dbc3c8421f85ae1bf20e9c15f03a5080e314863683df0e6c36e41dd801a080a0e7c297262906f61d185f482ef16cc12541758a7235fa0b9c32b061904b62d78c9481930dcc40e40bf8af6172205ac4b318ad027e25781ee813303e46ba40658aee1e6c3cf882d10d611a42a785c88093196c5e440459f021bac00d403f8be600a201dc1bd007e00ec0144031806217da009d1950c1900362df8013001a0a5c1bd839d077207e40f381cd03250036009829706f63cec00985bf008a032c0c980c90b6602f414b837b073a0ee40fc83350f66012400682d11b6a414441185dd0bce14bc3399109015d0036006801306f60e742df8193220202f40fc869103ba0b12024c39d052e07e41bd849b091e08e404f8177039e4c740dd4045802616cc2df80bd052e0dec1ce83b903f245441838691073a0cd43d9910d1046149a016c02502ea0d42009c01324560e6c39284010b7e02f4006837b06660114024902d064200b4039824d0d46131430d83d704e100b62d9802c8093004c9158725044d01162d985ed045d004e1bd80451e7616fc0068231205a0c8403280bf00260ee4981839f0e26495467f4013817e0dec00680450b7e02f4118902d0642019496d8f3b0c760cd41d780490026026413980b4817f16cc1bd800d008a16fc118902d0642019420192c1017e4c0c4b3817320bd02fe1bd800d008a08c4816832100ca100c96d8f3b0c760cd41d78049013211147b880b58ebe14fc0964065a5b616fc03986a3098a1afc05f833510fe02d401d80290eb23932022c5bf017a0ec41db85b30c7600341bd804500e600b416240458b7e02f41d883b70b660dec118902d008a00b42df86a3098a0452022c0bd045a087c022875320be26ec057800b00ca064a118c63b044d08be6fa83ea84571ea43d5883d10d2415c2e44227801a0b12112c747266108865e792db167d085e3b78a5683fb1c848af41f79cf2336411c41ef895a2aa20f3c05f014a0baa0eec74120be166c0ee40458e8208b410f80450169077600784d083b719343158694808b01143a941d987360e2203fc07f062a08fa0e7c5b3092a0c8a051c29703f20dec05141c5829639320d8c025038a05d632c87048243151c5f882f10afd03c62bd84788067133401980f100d500ce01b803309ed03c602a8059204d008e3b88c1a801b0dec2df800d004607e414b8f3b1712064a051c49b0eca08e2032d2c70d89008e011837b014600342df819300ca0dec02480231e76) (ReplayFast.packedGroup 6 0x3e387829f0dbe1b348238f7d1859002e0158ced0c1e0dfc2c68741073a0a5c0fc843b005a02bc00781910592178c09b82a9001642540e340a7898246a204fc85917ed023638d8dc10236202203bc023010600740ac81892202062c03b816f0f821fec091810d0b72297437c82a680ef1dc45bb4023810600740328023249a16f44e5824706821be42b9808d163228dc2d0853924be12e45028076811b008c041924d0b7a091c2b989cb0df20d0400e925f011a039c8aa809f0dce26ec19a80a70c0e1cea04fc5390b42027c3d887a1108e219c2e4910101e20544093838f0da62e8c60b415189722a2a046c065003a16fc0ee81f1089e2ec4240808d2439008e04191010106493492f81af249a16fc032828b0a722d1c041801d24be008c0c48329024e05440a941898ee230fa0bac32902a105661b5808282a71dc458e415182a20f4203bcaff00ee2c5a098c127024a2d72078c4b914dd02d605a8af501fa2c5a05ac0f901f6305a041c065003a1dbc63a808318820b3c05a8b7903161dbc00e806518ea020c62081270a72168458f8aa9097202fc0988868816b4b6c63784c90aa2049c29c85a122ae0e4413587c10eee1a1c60e8785094e02d437c931313760cd437385110aae155439983f70d9a482435a4083803a1dbc0328c75059e4b6c637808319d6476c3678c1d155203f425c8174810700743b782cf25b631bc0328c750a7216842df8b1f0c92064c55484b901e210d40ba808f183a1b3c0418bb6826703cc07441318f56054a084d26102a5036609987b0818b087c0ff8014813f07640624077824e438200ec0770316019403b809f003a272c37c85bd068215dc07384ad24be042409885a10a721724432886710d6211c3d0882d0f3e05640c48ba30236049c3128ad5056602cc14980d883132c0412f8ada82b3074416b8a328263019404f801d00ee16f4073925f021212b41a081f115ba2c84240865f0a7e0bd2084c4ad068215dc08485a10a721724432886710d21e8441e87ab19f204c41188ba0821315dc0f881591772084c88081088267211c87040e7873e10a206fc76f14810076032809f04ca15dc06f92db095a1dbc0738237026616842e488150039039e13285770495037e032809f04ca01dc1cf815f0aee07742d084ad0ede1724432886710d61e8441e879f25b6037c097833526261b9c4dd82d30aaa088c11680af05c6039c088813f031202cc1e38a4102622ac206fc1f501bd027e03b818b00ee0e7c2bb8065013e272c37c84ad0ee207bc00285a10a7217244328867108e20b492f81fb147e2c1c570825f8126049c32f82ac83f715dc2d085390b9221ac3cf88670f4233e41308a6705a6024414080dc83df1dc425689cb0df215dc2df828b0b4214e42e4886b10d21e7c3d5925f03f608c40f78b0683f7168429c85c910ca1fdc51f8a9304be049c19583a705fa29d204fc57700ca0c342d0853906221724435879f0ede0c3c0f782c480ef01dc9268249249a01dc0328275013e1dc429c85770b4212b42e488690f5607ea13ac57700ca12b43b880190a7204943bb839507220dac8808bda83d30cac3e087fb05f9027e3b88b8480ef493413a876f013e01940f4801919d61b3c1328d070aee1724433886b107a1e7c8ed92db0aee09ec03b88a105d509d60f4924d00ca09946838577003212b43b78ceb0d9e1724432886721b620f413a91db05f62d644508b8084eb417c675860f0d9e323c43e838d072a02cc8ed82fb0db60bfc14b81f904e90bfe5fa88a117a5092e2cf834b049607c20a8c0f902a1099629c853f25b6167a0f4c0651a0e0c3429c81e9062215dc2e4886b0f3e0b1468082be83d30c442df924d0a6e019418681250a72341c2bb85c90eee21a41ca83990f5607a414b83a705fe0992188c4af05890c3e3b88b32861b1dbc1e0430b824e1bfc87042eb9a022a1a13dcc2504f62ac216bc12717450b36093832b0dad0ab6978846881070e040af83a506620a7c8238f7d05be42d483e821f033a020a12fc5390b42172421a886904be301a148c86904bf1eac1184141865e05020fdc23106d62d920e8ca3919f229820e5c127024a29220d6c38f04bd04c60ab84c925660d3c07d81ca825f0a7c1d2815f015e07ec1c090b5025d037e543868b1481020e04180de82570e94198829f20fa0e040af90b5033a231409581310236449c0a780f3208e0b743768421035a07445c7427b895e15dc68085d1177909960c5823116ce3024092851884bf0cac1564231824e054a0fac4af0aee07bc57d87710ba22ccc96d8b2683df024413d41cb89ca0cec0e541bd878610b4030813a826f454416880a303921342097c3310dce41f47be819d0bd62312084d2db17dd041e38d83a302ba0e0c19881bd053e3e0414881370e06006c09782c3260e041c00a82df03fe087a032c065021207d4006863b0ede2edc16792db03de062c6378c41059a2c7a0a9c32b02a507d63b7863b00ca16fc5548b79097216943b88c7b25b6444c2a88c6f0ba230720ecc3d108ea305a062c25f15b10196256806502120034880818b018a4b6c3b782370266007432f85df17760bd20acc53f049504ce2bb8a4115621c2c11840c581960ea42db800d031602b40628159196a04cc88085bf0cf20b140ec8363057e1314049840325821ad40fa82b70a7e))))) (q (q (q (ReplayFast.packedGroup 6 0xc4034805722e601642a1900d1faa40ac09182028217008c3b78b268213008c3b78bbc81ab008c18340c580461d7a05fc5a1017d01968cf8fa502f1008e880806502fe008a05fc531017d008e03289cb0df2497c2de818b02be18ec3a185bf000a168408484b908ee008c29c81ad160e042c14e838f024e0ca406a823d0ffe031442581e082131dc451f817515250196926824906d601942df8477097218ec92680190b4216e48808a5d0df20424196811c82132d245b2829d0a72042208ec11d05e22f6a0ecc68906920eec39a4065a49a01943b8863b03e209242d08a55065a049429c807700be029407982b10d1a0e5453a4065a20201943b8824903b108ae02a813a83b318ec0f88a5514ea0e540928c8f0f8216e41b587fb14ba2a4c37c80d480cb44043b187710c7607c40ec92db06d601945168a45149e290c109822b149a1b3c1fc4065a5b618ec0f88065147228bc519853109920e54094824480cb0194530870914b501961308d330e121efc3d082c100c90986536821305822a2a0ecc63b03e2295451f832714e905fe0bf81d8835b14e42d084348213049c08481ac849f0db40d3832d058d092e4548886847b41045d1422d8ee22d5a0bac57b0a7205d2115c531040d05d6093817482e302740b886f68137159c2ac809b18ed08a625886d483a3160495540ef804e08a2064c0ef0191007622c801c80ff0d7403f41b98aea17420d7c5750455060e0d38c2482d30dfc241824f226e199432187c682bb197463d412b846e2aa2085c17f15dd01260248bb6820f1f6427e40c58ee22c9205ec23d142e2ce2032c1d11541003606281af00ee1dc40d7812b020e0aac006839d05a60cd470e80650dda30140858cd705c6174c0dc8733220202f2032c12b035e0e0c155800d073a0cd403281690b3205740c1829f0e060bbc16182df1e66470a0c1d1010ede0b140c18c84820f0aac006806502d218ec96b8107058a0adc3b881838ede12e40828c5082d3440429b412b80ca4932082c3910459032e42a82690305019603280c585560e9c006406580ca1bcc0628076817f04ac05f40c580ca032c15580c50019032e2c8815f099a0f942f68225066a05a2032c0650196008a032c18b0556003427f85ff0556003405582b7058a019407d82bf08ea1ed43d5929f029d032e8ed8076813f2fdc04f832507a5031665a80cb0dda0de419a8105018a4bdc12584ce818b0de41d4815f053e1dfc2b182df1efa031212fcef11cca143476842598e060b0a125c5bb0a1504065e28dd8817b17842ee8726801b01f40fd800d035e02f429b85a106860b1205ec3a105a606bc03b85bf017a064c08084ef053104062cc83a11b9e140408083a10879040602f810109ae1d0c2dc84a2848f009c114932a83e70e84169400d801a06bc00240ab8ee209c2006c00d048d01962ff87710ede02aa006c1fb0c76003403283950b4a092c16280d3016e0afc3e181f3050a1f9c12c867f0306021c25a8c98849717fc032424780fa01942ff863b0a6d08c63b78b42845b15d417b421f86623cd2100caef25b62ba20fdc1fb04021dc45e84201840207ec3b782c117a5080610081fb80fa1dc40d787ad044218ec2df8bf90a7204940c9863b17f20e84169833514ea12e40fd8391043d07ee3bb854903f632743768c0502161be439985d305c5088e0a581491ae9087e1b58bda83f715e42ba8bf283a70f2429e407d80fa074c0fd8201803a2f320fdc07d03a607ec3b78bd283f701f40e98a6b0b7e16f434b847717a1074e03e81d3010617fc11041d38316074c01141e18a26131c2fd41d38316074c0f0412b909e4872064c6cb055101f609580c9031601f4011902d03e901f6064812b00fa062c2de8023205a077429c85a10b7e432425c847715f2301c14880be819301f42de812b03160324011869703eb1dc454240c9825601f40c583ad04fa16f42df8023051a1a5c14581f5019211dc5cd40c98af614e42d080c9243a1e8443386b10b9107d63b88af880fb04ac2df807d03f640b4041407d82560e7c0af82010e820dfc04184830b2e17a40fa85bb089a12f420285710a1601f414c836920463f020fac12b043e0a340fa8543053201cc750421f8ede2a1a100c12b03ff16fc0fdc2c50ede11dc61741f58ede30520f7c76f15f5036606c92b28257062c0f7812b0046074e2de83ad066a1ef452e82f30e220f9c6d3847f20fa3e8c64182a103a645e20f7c12b03c30de41d6833525c904ae09580830bfe16fc0f0818b148211dc59941e18eda062c138412b81061dbc2ff82c502560774232412b8a7216842bd812b057e48743d0886709721722095c5390b4215ec0f084b90b9221a43d58231025631420f0c5bf08ed02ae2a185390a7e319c0558c8a83b3008c3e78082819307cc06441af8dce4c4c6758597004502ae0558c84822b04543588ba6834306bc0d041c79d6e3bcc0f08e92835f06bc3c38ede835f107c2128ec483473b7c76e841d1d9d06866aa8edc831301041f8416f80c604ea0acceb91dda052c72a410d821a3f742a241539d42068472341518c66006a09fc13f0cf904de8f19248821b169c18540f186e60a1a073c4cd09e9000e1d5824f01ce000c1a680f10bb2080400d40f18db644fa073c5e70d1e068a01dc38b0b3642a401d40af86ee1b448a490e91ea5) (ReplayFast.packedGroup 6 0x1b9c3be81db055d03061cf832f04b60302063c183073e038c19792c30183328409a88c50422031c06040e3823a03540d3832b0316041467c87b70fba1dac07880df030e03540d383930316041467c87b106e6055c39f82430046038c1a28cf90f6e1f7404a83730cbe086c0d286ac84733bcc3588ede846304f492181fa845b089420d8ee8844b068c21284191da5085e03b885a83ff4264850845f1e8d0766098812316e9071e27d873b027a339c0fd41198b1a46442d683330e36206c27481190f9506be29a820682331ce421987cc820f1bb46bd40658732304201fc119007e063c55f403f823200fc571810715ae019456d85410ed62b846898ad3022601cc4074065807e2b8c96d8064820f04643b587fd15c101963b58ae0807f18ec56e81190b62432456a85a922ae1f043c2812914ba454c1d086f921c20ef456d8ad3066a0b4c0ec82988047007401183b7007e0194012810703fe0cac0d3839d06f20a7c12c82de820f06b40d78107007e0edc17186e7036f1dac06f41af852e04741db81af0bfe1bcc8ed8183015a1bc408280951c5506be06f876b020f440406a4065852e047432c81e70cba037c1bf9136807f0edc00e8297007e3f6441c8fa1219601940e38267036e360406f876b22660352032c11d03ce197406f837f063900fe01f82170052037c112810503160a5c08e865d073a1dac06a810704fa04f40d381af00c9089610b802901be0a5c08e803f034a0e74140876b01aa373c42282f90306350400d82218c2e198210bc029050206941bc803f052e047489b905f03060be4082403f8052440406a803f00631dac018403f80520a5c08e9139000e002413681a5050200fc08282f90bfe060a101cf0f1e8e052c7a841ff865a057a0fdce5d1cca052c720415d846e023c58f40498092197c0ae41f595b2197458e41ef84722ce432e8b7683cf0c2467681830cbe0472013c361004e0b720f0c0470b6643748da877b220d07763b580d48393065c8d941bf8b520494271400180021f6a0dcc0011b8906be0008834835b00040df41a780022a420c3c00114e5060e0008aa482ff00043b94179800230d20bac001155905b60008b7c82d30004529415f80022a0a0aac001184104760008a648233000456f410b80022c42084c00115ed04160008a3c81bf000455c40d580022aea066c00118c9032e0008a9a818b0dcc06640bf808e4372058c67904a102ae1bb83711461029603c8cda814307e490690e4810f181c90c408387de3dcc01b8e3080fb1d143a3801a80ef191408c406586563ff202fc05f00c901b62c685f880cb0eac7c3405f8a5a46fa02bd0db0575011e112806c807711c47b9403180021b62014c001030d008e000804714e500760008046801b00045568aaf003e2ac2001d2db162500060068001003a40b4041800104c60072000c003004600a401884b90316000c014803b0f6e1e7c00081ef0ede2e740479220806300043b78b588053440431d801d25b6000c011800100fa2d4459a8b53097202fc1248ac0803b008c00081ff045a02c4349807c8007008c0008a4700521dbc03e8a8700060072011c023006240b402f80828063008c96d80310b4a000402b805f059633ac82f86e30ede12e46128b9d020a15d4041853f1812120c33285c9066606740e4886b10d20c7c3cf87ab023648840b6814e80bf440402bc03100020d1c0fd403b800207bc90e876f173900c601180010ede2a1c01d805700021dbc543803104c6296201dc00100461dbc1248a86806300043b78a871462084c1608a7c804705ec2df803100460a5c0fc843b0326079c03b4023800207fc014863b000a07ec41080b705121f0c3e087e70ff6008c1b58001007500c600081ff00ae00040ff803100520a341df4057a20207ea01dc771180d00c60008771173500a600081f4803b000400e8a7c804704a412b40018046000402b8029010640b40c582310b4a00a40008023010640b406a92db021212e40dc40298002015c011818b00be33ac36792db09721dbc0148b81065a03f429f81af02a900a602f84b90b4a06e402f82930ede0aac02b8001040a00ec96d8023030600c40d4863d0102188c0144031865a069c02f82ab00ae0004102803b08ce0a64121803080bf008c041800125b6031407e857500ae33ac367824f065a1fcc40687af114207c40c5821704d6495c3b78a95153e0ccc0b4405780ae000496d837f00460194041805f205a165c08487550a7e1b3c37084b9035d019600092db00be015c155811306fe0aac1028279034e0cb414782551f2d017e07c80fd0215015e00092db06fe008c15580df0eb2020c345902d0b2e1ed406a87550fde1b3c127400180ae008c000818b0a6d0006011832d00ae0b1404185a500020afc0ee805f014a14e409280f305621a341ca82208003008c19682c50106015c2cc837d0556081414781a700ca02ac08e84a7096a021c22680a1019618f442e88550001032e1ce83b91ce6032c42e8000823b0aac02b837d0046020c2cc820500ca069c162828f00e2047413f863c823b0aac01180830b32081403281a7065a09fc73940ab82f6008c1628221053202dc7388f611edd015e01180ab059614dc1cf868b0f6a1eac07c857b00460b1419686e1029a171c29c811b000a077497a82bf016621b2018ce73205e)) (q (ReplayFast.packedGroup 6 0xc0598c13018e437c0a740c7810229ea059c07b0346000c62180cb07a216140a640818102344c0654081818e02cc040876b0166031c19a80cb0346000c03d808120c603cc6688c5d10221c5431d82e7248601cc0fd408180f6032c0d18003153a316c95980fb08ea0d3c19b83171756020462a815f18ce20448a986f90c661a1c62f871d0199057e03d81a300064acc19c847517560e9c83a8be0818f068c001807b018e03cc83186f301962a7418b814d8f2e3152063c0c70195042e19a84268167032c03d81a3000602cc5b78c43169a418c0798cd1018e2daa066c47f1101031e2c486ed066a03a486e8073046102ce03d81a3000602cc5a686f316d603ec23a8b37205a2da418b8a4a816701ec0d1800306de0f4407c858502ce2da4816810b166d01ee065807b018e063c5a680cb1a2602ca063c0cb0166163498980cb0166007c03d87b121b630546e0827702be303a059c0cb00f61ec486d80b30a02053406680cb0f62436c0598501029a1ed441f818f018e0cd4267410b811e292a063c1a300061b3c37681b8816702cc0638004819b063c5a640c78c76070406540b3819601ec3db88310f62436c0d180050c76031c05992490722455c0918c67153e30540be854f016e2f8c3cb83a718ae08dc11740c786661c6c39c87350c12031c1eb842c818f1c6c31d80cb00f61ec486d8c151b82046c404810a80f71ec486d80cb00f6031c0668005029b34cc13b81d0819b032c0c780c700f62dbc0a6876b0199053606587b500f62db40d1800301f21eac38a80b324820ca40a641d181661c5406640c780f61ed441f80cb0346000c015818f25b61b3c0638b6d037307445b540c78196007c06380cc80f701ec05980cb0346000c3da87ef0c76089c367802b037207060c78b710ed62dba0dcc7b50346000c19480f90f56048c0a6407b81961e5c199871b0e721cd4304839b05560f5c38d87390e6a182418d81fd06be01ec2c4804680f7068c03d86f6821716b4199871b0a52087425d856b021506de84a919a834706440654175899a35da085c73504de1ce203dc18f0006344c3138113021630345b58c530056007c1b785850d9e31740b581cd07321ec40598c1121b6408c0db829700f5042e001810b02ea45243da883f0f62436c1b7858119da00ac00f86590d9e073445080b320460a040d181b716e22f8c2ed8c56836f068c8118281036e10c45b441b7914637040af8bde8347007c54f8a4b03e2057c6e041759a261d246058b4d1796007c60a85ab045205d2085c00b00f701ec056810a830f302c8a48c52829f1e5c60540c7873216ac0c380731a264b6c0c9814f0032303c0898295065a031c723414f991e04943e087ab0f12053c19685351819064e0c88626830f0e640f88c8f00564b6c3df86cf153220f40c881d1000505d654e8d1314f503360ba8003032203320bacc61019a05d46338d13182a4b6c62e85350df6081a0bacc61019a0ddc0ba8c15066a063c5b88125030e05e462e41878a6a03ec97592b282f31bb42674175819a161c1bb8c430f621edc86d87dd031e2dc42d481251a66060419380b3067e2f8c199843b153e2eb43cb821918ad05062ab8d9e821b16b4107410987da2c1408640bd817a0ad452640c181262c5c0478bae800300040608108825f07948b1410b80e63892078c46308c23f0a03dc0f119e9000e0858003162a04bc00f8b128007042c0978b1300062c340a08ac5073205d4059817900f60b920bcc141158a1be438d8687161d01ee0978b13021633b4811800308de0ccc6898113161a1ce4039895f0f9a01ea0bac10b025e2c4c68980030c4e05045628af306521fc20afc11b024604640594141831e042a097c12f02be2bcc0a08b0f021616c440886f9031e2b142d483bd219202ca0afc15f0ed607cc58a415f825e0a040a08b0f021616c440886f9031e2b1451a85a9024a057c43e87c10f0a43845868715239602cc25392b482bf02dc8808ae4828318ec097c76b162902ce059879702f102ce0bc8a8902be2e7c0a08afd025e30dc2d78ced0056183c61886770b0a12c4109864d08a619444368bd501660e74104415f82f204bc61b801f1872063c5ad85ab02822bf4544902d1862002c1148bd4828306440bc412f82f204bc0c88afc825f1dac0978bd5151205e461c8811060a01cc144818f02f2204431d8b5b05ce490c1ca85a91cb635d41db80f3046104be3b591011871043637191b881970074065406980d201cc02c8440820b0a7c1cd81d281ab0de40a04031825e04140c981a302be06e406a81a700620e9c0c38683021a05d496d81b683730e9c0c38335034e18ec0ea81f1024e0cac0e08fe90482462a097c19324be03540db8193020a04bc0d64105820a06b208ec38d071e008c16941058326041406a83ad05a648cc0114105823a064c082876b01be0e7c2ff81b905a6084c0114031806207c20e6d0ef044d068e15581ac82bb068c112822d1da104c60ec81311875047e03e811e825708140ae812a81e30814078924f011e2c2a0c1ce25028e389a0aacf391e0a051c78941358d561a7c77c40f18126493a071c5890171031e1db8e48818303ec0aa40938122024c01f4031835a1a6c01480d5018217fc01840c1818e03040d381cd2456061c19581c1066a061c06a876b0d06037c83b8f811376) (ReplayFast.packedGroup 6 0xba4056832b0062048c05e8f070de238aa018c33509b202640288bc700f600c2028c029066a008c0c586791ffa029c7de40319f6e1e047fb401794ee29140f38a74801b000c006816509b2044c1fd8023013216343f4801189b20424072807b1f89003604c8585002200340e64011948e2a140f38a86801b1b4452a85031579000e001800d0046007c008863b03e2008c0c78a4701f20ca40938fe08023008c0c78a54801b000c31d81f10046007c04c8585072200346088a84801b003431d81f1025216a41c880030046204437c801f0e860ba404c858502ca02ac6088c8f1aea29fc3df87c101e616243d088950ff633e452c865b1ea61b3c27c8025054e03240088258801b18ec0f88391037e000c31d81f10046007c3848a84800718ec0f8802310221be400f875b0132063c0858003001a29541c886868007008c19a818f06f218ec0f888110df20ddc001816d06560b52001c3770e7a049c1558157072216a469981bf1aea1efc3e187c101e603dc07a87a1112a066441487fb0f0a26547a980890d9e0b8414d80d70602088c2898031099601443148017104a220c0eb8103239205340014099804607a4526809914fa07f451b825f155216c400f8811154e0cd438a863b05ce2a2c0f88131072216a40df8d75154203cc37691cb03f60834039425f813229f4014876b154d026612f8a8b053a0264553802300561b3c96d8aa103fa0ca466e8a3684bf026455392db1542008c00f8aa903d229340c88a3704ae45240f887b100ae046204cc1e9149a008c3b58aa90e2a18ec54581f10b5202640c88a3684b706cc8fd4259945e29d404c8a6a812b2a9c51f809514cd095e29a80fb024a09dc97487c0849f21ec12741e3997e078c19e404188da01042768bbe849b215c84a813a8117022c78d41ff8912103a0facec11d9e068476e41d19de63b540d68eea826b3bac76381d31de5037e76a8eeb03423b1a059c1ff01be02ca01fc03f0cbe07d2065cb2501f2020e61180fb15f101c6065803e800300041f686150a0a2c1430c80b50eb207447728ee1010601c43a5809101260af41268af880030fb430a8505160a186488e8001026a3bcc73e8ef5057a1d2c2e687511dd2039461141358a0a2c1409a867f0d563bac0d680d084ab1c6c181424f8a7a4114216424986621bb4935424586f63cea121c1a11d35090639d90dd030e364a080c2a30dbe0402118c0e5046108f605681f910c108de77b81d31d9908c603d8ec2845f38b471781a11c65068e0d181ad034242ca0d1d0c7034642c2116cedb1de208a60d08ecc844f06e403142258f2e020210ec08105b2060210dc14107fd086680186b1200d08465b3876b16c9083e0dc825e8413117c2318ee0840b117471641fd8322008a0f4c18f004501a6034814e83cf16ac28741dd9ec204b20edc0e50d4105b60b681db149e077414a81e716fe00a48168b5116e60dbc21841e7949e0a540b6876b06ee2e0421888110e2a18ec1738b7316be2dec250812703aa01cc6d38e6683bb293c14a816d1676079c5bf876b06ea2e040c881dd159210c45b941e7949e05b40148b5103b6023c0d441dd949e0a540b681910e2a18ec2508ac916be2dec0e081b9011e0b320edc1911591054636081508087162402141d98cf201240958f3c83af10441fe40038856000a0eac6410005074e211800283a312ac00141c1896e000a0dcc53b000506b620e8002834f106400141a3882e000a0d0c4150005064e2098002831b1094001400f8662003a095c237025504161978104831719640f3402786a6009a014cd13005101fe1a6807e81e33f2c0788f0a830f182c0c4418583ca19f20c0d2db000905f600f800482c7052c010413f883e000a087cbc51b9103962a0800280c7464400240458e1a1a0200ac4c110e61fa2008c1f906f60e741b44009a42e0394008806309821124020801500121d9c93c858f031a465c08785ad008a1cda004d2170022018c07284c10892010400a804d09e6002439b4011827e1cea004c009002219f40c6810f81ca04e438d9196808b1bac0b184090a3a011403e84570ae1029e0539217021e1e5c2608496827f111406284c30c05043e39d8333066a043a053c0a70e52064409f871b02fa063c0f2417d8c421d9a09fc19101ce063c09e87810b12045c21c85d6814f029c19983350e5e043e0c880e7822604fc2c480e6814f063c3cb810f0e6a180c90b80a6821f0794072813d0322085408740cf8b5a0bb420187e9098221cc2ab817d1026468438d91a5019d059e0b3811d03f505f68d088130e36061492a412b82562eda063ceb1018e38ea0b4cf5f028e3d9a0b3c1fb1d66051c724415f9dba39340a38e6282bb3bb472a81471cd5053e0d08449000505362548002823b05140a48e4e81bf118458d40d19df2122c76a40cd832e36d2065c0f901f62e5a063c0d11c550316223815d000502ce0ff8f4108ba3d0a04fc09f0005020600e8022805300a4011407b879a000a011c02306d601ea018c5170a9a1452011c07b03ae01ec0d381ad0062047431d81f1024e062c1d0816905a616a40c081e9004501ee03d81dd01bd01ee01891db0359000e065818f00f60204059800325b6068c3b0400381664b6c06580b3010201ec0d1800303260c5c0628187205a2ea48a48b928167020403d80cb0346))) (q (q (ReplayFast.packedGroup 6 0xa04acbeb01222bba047c09501fa024c0478b1c81fb02540498bb481d732fc65781d3197503965bc809115a1035e784845d1e1d01a6081806881a3060c71940cb88c2081204bc6070392191c08480968183086435590048007000c04c865b147d020e04182ab01fa032a05cce4f1ca206b472540759d62071476e406b997a32e40e98cac80af049402b406382de04f41528d62800f001c0208ed51dc2069c775404f800628b2020c0ef0082001c0e880df1dd63b5488e872d01f201d4094850700c5010675b8eeb000e074406f8cc304a2052c72980d70082061a003c007079604d4317804f00d6094466181ff1cd20fdc0688eeb02923adc35383b71d4902c6001807b14821dac51f406b81ba013e0038ee1027e3baa003c1d504a23b1c7798cc30c1608941f683f101f2001c43c80ff016202e201bcef10372030402780e500d642e40d381a3006e4302035c1ad03a6063485590b7006f00dc0ca806b00aa14ac00280c300c5039676d81ad1ded02c624280e6809f03040dc807301ca08dc0588005005603d408c8f25009e39640f281471cd902c603980b1018203946678ccd01d603e4244813681d733340608237199e03941f691350bba39640a381bf1cd902c6060807301610396773818d1ded030606080e5017a058a072c0ef018301cc00cc1af01d618bc7788ecd0372039409f8ee7038244a40f88019000a215c1bf8e37028601b406041c19de203ac0e08e6d02923af409b81471cb201ec19a811283833334667862f037f03740ff41af81d648dc88e8187000e21e407c8ccd017d03ae07581b900e608b410e911c8327064c03241ab81ba15c20d0c18907e246940b341938d4e05d676b8ec903423bb20b1c0fb01cd03c60b180f0806703fc07c8032802307d400881f51d86064c768413382ea18b4099807304523b6a099c1750c5a179c099911d01f204a40d580750d520bec0cb41ab8cb2089a099c62b026505d631680eb80e63bc206dc0db005e03aa040c0ff010100360068eee810303e40ba402f8c1200bc39a4031806202020d2cdaf0101066610d80808087010c0404191848202020c7c1dd0101062e3fe8080814f029c04040cf819e0202083c10701010026004808082fb0bb40404015802a02020b9c17d010105060a0808081c7038c040410d821a02020b5d1cb01010596274808080bf017c040406d80da0202005c00b0101055e2508080829b4734040413790120202099c63f0101045e08b8080825b18840404085810a0202094c2d90101047e09680808237136c040402b8056020208ccced0101042681f808082074624040401f803e020207fc5ad010103ee2d7808081f3162404040f78b62020207ac18f010103be25f808081cf173c04040dd8b9a020206bc5cb010103262c780808187163404040bd8b160202058c081097e3b9c77b818d1de102ae2608080813f07040a68098811b111404f40898fd2020203dc1910101019675082431d3901860e080dc80af049c108405189620bc200ec1910039008e7f686b71fe1005e95d8994801b00347724011834e04fc75f400d827e3b2a001c00d25b602642c280230006004400b83990ed600c454280f91ae230443d881f121b60232018c333031e1bb40748249042a1cec38c85e50c42191a00bc0230e2a4b6c0c780508023000c19980230e2a003496d80990b0a2af41bb865b002207c493582490d9e0d9c54340118132003496d802300061c5455e865b031e295c199858502ca16a40928011087629dc1ca83271aea04cc5434011815a19e40958f510406022c05381b88007008c00692db031e000c04c858514922a4c3b58a950c76042c0f88a79064e4404536400d8006008c04c8585001a00445468a7906de03fc0c7816b015e29243d88a9321b6007c54a82771b8207c408d80170016097452d4017804629b4109926f00da296a008c00d02ca1d6419980230e2a02642c2818f002e00ac367801103e200c402b8ab100ca29fa02bc53504ae081c543403182da06bc523401180460264006833302ca1d640c7801702261c5408c811b006200440b64031801a05943ac80990b0a00c45588a7f01863702018c023001a05943ac8113013200460678010802f008c38a858500a2018400b803103e21dac2d6871b150a1cd439c8d710c121bdc3d8805700890186558876b155d00c612b8016801b008c0b2809906f2063c19a8029001a1c5479d800f00c207c40288031155e095c55e406186f20a7c1cd8029066a1c6c12a821f021e0f0c318806122620e9c08f818b016100c61cd83790ed6196c1bb8281053e16145588cd10f76226c0d586cf208e0b7c0d2861d01de0be4534400d8052008c0c78003151a2a4c5248cd10f621dac4238a95102218ec37c81f1039616a487040038046003496d858903d2000c04c803106f20cd4376873b0e6a18b403d8d93022e10e4120407b80461624174872705461b1c16f862105b500c602880230b120ba42c281650722048c018876b150e30440e686d303e21b3c37c90dd01ce2022018cabd026e2a12006c1e9001a000c04c858502da2ac43b58aaf249200a43df87a714fd0036011818f0019005e54380af1579003626c800302ca008c006802901f600c41d38017071e01440b98abd06ee06fc19581db019e07c2028ca570ed62952018c33509b2) (ReplayFast.packedGroup 6 0x944380403d81aa093c1f9869d01bd00c60f2807b030a00c43b3403b81f605ac0399289087e01347bf402d8ed62b3a012d2890455008e000911d03361cea00bcb99019638d41048ec6801b054c35e815e800f000400380f702ae053408d863b06d605ac00480c9000a0cd407a8017024a049c0b68ac3169602bc5b24007866600040c5800d000e005e1db8022801b05044098000800f001407a80568003003400380c500e603bc00b81b9001a001c03c808d066a01ec0128119000a00b489a8001017100b601e8c590349009623792db0102060200bc335000e0034039808d08960edc025400780e6001c00b833301ea04f424580e100f6006c34283b702a61a9c0ae401b80a6001200bc0fb002e02f40734017801a01cc0a78007005a1e32003c07301fe003419a833300f6001c0a780e702d603d405e8113013e01140af400780360ccc411807b066a01cc0068225081a121407a80251cf20114004805d022611bc01d800701a20ecc1db80fd002e024a02ec0ff001a02140c481e304150116090851d234a404c021819a804b03d4242840d066601cc07f800d004a04e407580dd08a1009607f804501ba006c1998823066a01cc00683b703c601cc035848501c6148439886f70c2e017200dc333066a03fc3a080c3005604641bf83af0dc61b6c39586590c1a00942058485091a05dc00d84510ca2019a006c07b0e5a1f9419983350e5e089404b8d8100e6001c047800d01ba03d41db81b100be078488e806480bf03d402f804100a706e4029406582261acc0328ca700fa054a006c0730e5e03ec112816501ce05ac04f80970012032488e8007173200343a580391c9a0cd4041408f80e61cbc03d82250056025c0018006810f118422f8ffe80ff05a40a581491eb101f631781fe80f332f465881ad197101a6326810880c301cc046405f80560012029c0571cc900f607c80be805b03ec0b5400b80f201ec11280a5015200f40a7822500f603d495c80ad052e002a008c4430021002e07a807b01f602b442b92b906f600b4005915d014610ec30382b9010e19cc16890cf0176208a00ec0ab031d005e7e8823a8013014c1db8009005e01a40298099003a005c03080ad0532017c03e813f00fe1a943588f5480ff3d3c34c8f4c80fb0184004802f00a60a6400b83b500d218ac13482670c8e00bc2f18015020210dc7d0811480c30024017801701ea014c14b80610c5603ec323816b00fa00547b08b310e4501f6004802f00c218ac03e801700a60a5c07d80e70aba0ed41d882170d2a19541b480990c8e194c0b58069003a10dc24c8401080e04542e9911100fe031c39a80b5022607b408e8e4080c3014c14b801701ea002404c801d01f6039c2ac883700c2222a034c00900a6026400e8017032e19e47d380870c0e0a5c323801b0c9e03d41db8061823e063c0968d590d922cc40ad811102cd0026029801701ea0edc39d8061001219e4827860f052e03ec08f80e7166201a2004c08f0d62027c86290a7029605247e680090431023e84f90bd029605247e48239011e0862030c053002e0edc35586b700c2428485f814b02923f2c77080c1011f002490740618d6e1a7c0298017076e1cec07a8679209e0a5c08f8f611dc5014e04c80610216034c21b807b00ee023c93280d904e6014c00a40d3821e042c00b824501ea034c08b80ce81a703d402080d2821f005c03d80f5011e1f941b5863b05ce034e0988022811f02b433c801701a60a4c0ec82830ed6023a085c07300c103661bd823281a72edc3b58bb480c3026400b806101a63a7c35286b11d4e021c75240d38d7a1acc3538ee1010e3b8a030c017052a094a011c0230d7a1ae48014017802e03640a8876b01ea2de200bc0d900f60264253801718f616ac05582f117d601cc0308c3f066610ec2678679011e2ed41b1800703520b0c1e2406181320a5458e92490a061f0c60d879f066a073c0478060802f036403d84a70ed62c7c0698c1d18861edc3cf810b18820ccc04c8017048a10ec140921517d9005e58f809902562edc149801682170ca40918d9c81a72c7c1bb833501a616a400280ab020e3104195817903b631ba083c379066a0e6c14f871b043e095408783d681a70cd458f8099094e041c018860118de33443d887b721b61e7c0698bed052e04ac9108bb6820f05ec62083910a1e048c6ba8c6f01e6041c37681c681b301ec1b5863b028603d4098816301b218ec0b985a906d6042c0b7817515fd042e0f581f281b318ec0b985a906d6026425380d915fe05bc1788335039e2b9a06cc63b02e616a43f286f906d60264253837701b205d419a810b039e0bc45f2417582de070c601416f8fca1be404c84a7077a0bc48808bcc82c70dac31d813102e62b1c5ae83770656070c18c8b4f021605b20a1c14302a303d45bb414386d630fc31d81730fca1be42d48391077a1a1c60d810b18d904fe047876b025504d6055814e8213183c0a841038e321ce2062c073018900a60148112808303d409e4037805e222c22c802f006e04241bd83b906ae07dc0c94037806e116409a8102806f11640488da7006e00bc32380410312447491b816701ea04a40f2404188b2433411881750eba2c9c34c92db032e010209ac95d1e4e001c34c8174821311640568093020738cc715822f0296062471240fd80f6)) (q (ReplayFast.packedGroup 5 0x3d40678040803303d492a401181f60064007807702fa01ec07a8167087e10dc93281650332005c008843b1ec2009a00cc00f01ea033c07d800f02fa0094053807b036647fc03b80f50072000c00280571c4e04fc21d8018801f000c03d801b001e008c12d81b301ea441c06d8da7000a21e41074023801e006c017800300f6008c01580410c76089404f8009016201d442d80368057015407a8ce0801f000c07a8025001e04f4011c07302cd003e07d801b00561ca40b280f501861d0400180230c5618bc0da800f0ad6135497d81768047006c8d98118803f01c41498758803703ec001873b0e72006c08c80f5003e0594012846f00464344039802d02cd008e31c80608037000c39c822500e603ec011814f00d602340709045090a03d400d851b01d606aa016d1a50a4621c4046400380061c6c39c802f0e6a1404174807b005a041c03986470c5618bc0948133022605c40ac87490eba1754125817e805b03ec00180f5015605ac067402981e202ca007c52b021a10cc06d4003844a000c07a800f00f602b442b843b020a47ac0db8166800703ec07a800f06d601ec001843b002e00640b38f6100e6009c0b2806d087e040a013c07b000a002401380b1024a16a40488029005a02dc3b58094805b01fc7b4401980f6009400c80050012009c09285a9016202447328535005201ec25882f10ed60802014c05115e1009e004804f012200b40724017804e00a400b80191c5605247194029828e05147a240279e323c540a58e27002e006601d86f0800703d4007836b00f600640798025000a19e409f808b0006012401f81ef04ee1efc3d083170011009603d92db0051006607d80f5001e0dac03d8167002205940558072802f3c1c78081491e1900460028679027e080c0f781251e323c040a58f14801f07941cd8225002e018c0978011007a0fc4007885b0119005e07d8225015604b400c8165023e009401e9219002d006607d822500b604ec364843b002202ac09681650cf2009400bc0fb02ca01ec12681e5007a0fd400b8008802303ec02d813b0d920a940768161044a00c40f2839b00c604bc021803d07ea004424380dd0ae21d143a3819e801f03ec112803103ca0e6c08f80ab00c604bc252803d02b2026c22983f1001e0674046802700321cd43ae80ab05d2077c0b886310e9205fc45388850baa06e42e1403d873600bc39d87390c2a0c4c046814f0156358a013c2210375003e33f803103ca0e6c1bc8601053e4c1c06a800f0cb2091c07d856b0aba05842b7885f033a06f2007c0fb004e035414f8379260e01ec074800f0c020e6c01e817d07ea04d4321847d0d3a) (q (ReplayFast.packedGroup 4 0xedc0b28333025a006c0be833500f6047c00a800500ee001a002c6350026001438f8694801703ec03d8003066a0004096811301560edc199801b02fa4994006400981f6000c00080ab075e0edc0be833300f60024005823c801303ec8808003000202ac1d783b3076e0594199812d003605f419a807b000a07e405080cd09350016089813f02aa007c35e8f0a800703ec004816b25b603e400182250156109c002819100e6017a002c0fb044a00240b580ab084e4b6c00780f50006004400281b900ae01cc73240118dd203e409b8033008e1ca40d0806a801f03ec004816b0156089407a80f9000601ec02091a5099a064402186ed22d5002607d80110e76003c0be807b001206cc30191ff0269002607d80110e72003c0be8003001200ac04440098006006407d80110e760074307800f02fa01ec932806f004600240558021016600a400b8149010d007607d8027001e05f403d9265004a008c00887390e7602741bc80f509be08d414c823f00d20072013c00f006a09cc42e80590029009607d80110e72003c0be8003004a009c015c16701ea037402091a50a461c8a013c003003203ec007817d00221cec0378025004610ec33c807b015a002406e8021016600a40a58149010e035a012c089001d008e0c5800e8023003c00180110037) (ReplayFast.packedGroup 1 0x18001066a0ccc03d80ab025a006c07a83b7022600240028f610019001607d800b0012000c00080ab0766)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32618 : (runProg 6 (evenMask 217) (s32618,get4 s32618 0) p32618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h56 h64 h72 h76 h80 h84 h96 h103 h108 h120 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32618 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R Z7370 u108 108),(R u1 Z4 1)⟩,⟨(R u93 Z1083 93),Z4656,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1791 u39 39),Z5586,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2528 49),Z6610,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z3848,Z7635,Z247⟩,⟨Z1201,(R Z4832 u72 72),Z1201,Z1201⟩,⟨Z1975,Z5845,Z1975,Z1975⟩,⟨(R u56 Z2791 56),(R Z6802 u4 4),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z491,Z4152,Z491,Z491⟩,⟨Z1386,Z5131,Z1386,Z1386⟩,⟨Z2189,Z6122,Z2189,Z2189⟩,⟨(R Z3020 u60 60),Z6901,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4404,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),Z5297,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),Z6406,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3326,Z7095,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R Z7505 u108 108),(R u65 Z32 65)⟩,⟨Z1124,Z4706,Z1124,Z1124⟩,⟨Z1830,Z5633,Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z6692,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z291,Z3882,Z7707,Z291⟩,⟨(R u93 Z1286 93),(R Z4869 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2027 103),(R Z5978 u4 4),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u56 Z2846 56),(R (R Z6822 u4 4) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u12 Z517 12),Z4198,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1411,Z5172,Z1411,Z1411⟩,⟨Z2232,Z6186,Z2232,Z2232⟩,⟨Z3041,Z6948,Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4464,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5447,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u45 Z2383 45),Z6452,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3397,(R Z7208 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,Z7527,(R u65 Z70 65)⟩,⟨Z1147,(R Z4767 u72 72),Z1147,Z1147⟩,⟨(R Z1865 u108 108),Z5679,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 (R u20 Z2647 20) 56),(R Z6748 u4 4),(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨(R Z325 u39 39),(R Z4004 u72 72),Z7806,(R Z325 u39 39)⟩,⟨Z1329,Z5060,Z1329,Z1329⟩,⟨(R u103 Z2061 103),(R Z6010 u4 4),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2921 113),(R Z6840 u4 4),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z563 u76 76),Z4232,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1475 29),Z5220,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u12 Z2257 12),Z6242,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6982,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u20 Z941 20),Z4506,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5497,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u64 Z2441 64),Z6486,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3463,Z7245,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,Z7567,(R u65 Z128 65)⟩,⟨Z1178,(R Z4806 u72 72),Z1178,Z1178⟩,⟨Z1940,Z5778,Z1940,Z1940⟩,⟨Z2754,(R Z6770 u4 4),Z2754,Z2754⟩⟩,⟨⟨(R u1 Z408 1),(R Z4044 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,Z5100,Z1356,Z1356⟩,⟨Z2156,Z6062,Z2156,Z2156⟩,⟨Z2979,(R Z6858 u4 4),Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4342,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),Z5252,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),Z6350,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3258 u128 128),Z7054,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u20 Z998 20),Z4595,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1753,Z5549,Z1753,Z1753⟩,⟨(R u113 Z2508 113),Z6546,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3536,Z7315,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,Z7390,(R u65 Z20 65)⟩,⟨Z1102,Z4671,Z1102,Z1102⟩,⟨Z1799,Z5597,Z1799,Z1799⟩,⟨(R u113 Z2550 113),Z6624,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z256,Z3854,Z7640,Z256⟩,⟨(R u20 Z1207 20),(R Z4839 u72 72),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u103 Z2008 103),Z5856,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2828,(R Z6808 u4 4),Z2828,Z2828⟩⟩,⟨⟨Z503,Z4163,Z503,Z503⟩,⟨Z1394,Z5137,Z1394,Z1394⟩,⟨Z2198,(R Z6144 u108 108),Z2198,Z2198⟩,⟨Z3025,Z6907,Z3025,Z3025⟩⟩,⟨⟨Z776,Z4420,Z776,Z776⟩,⟨(R u93 Z1535 93),Z5305,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),Z6418,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3337,Z7174,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,Z7512,(R u1 Z41 1)⟩,⟨Z1132,Z4731,Z1132,Z1132⟩,⟨(R Z1841 u4 4),Z5641,(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨(R u49 Z2591 49),(R Z6719 u4 4),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3889,Z7725,(R Z295 u72 72)⟩,⟨Z1304,(R Z4875 u72 72),Z1304,Z1304⟩,⟨(R u56 Z2042 56),(R Z5986 u4 4),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2850 56),(R Z6826 u4 4),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z531,Z4204,Z531,Z531⟩,⟨(R u12 Z1416 12),Z5178,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2238 u108 108),Z6192,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3080 124),Z6953,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u20 Z898 20),Z4474,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u93 Z1593 93),Z5466,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),Z6460,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3433,Z7215,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,Z7533,(R u1 Z99 1)⟩,⟨Z1155,(R Z4772 u72 72),Z1155,Z1155⟩,⟨(R Z1870 u108 108),Z5696,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2681,(R Z6753 u4 4),Z2681,Z2681⟩⟩,⟨⟨(R u103 Z345 103),(R Z4016 u72 72),(R Z7825 u108 108),(R u103 Z345 103)⟩,⟨Z1337,Z5066,Z1337,Z1337⟩,⟨(R u45 Z2084 45),(R Z6018 u4 4),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),(R Z6844 u4 4),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z575 12),Z4246,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1483 29),Z5233,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2298 45),Z6250,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3158,(R Z6994 u108 108),Z3158,Z3158⟩⟩,⟨⟨Z980,Z4511,Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5508,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2457 u16 16),(R Z6506 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3495,Z7266,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3760,Z7573,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1184,(R Z4812 u72 72),Z1184,Z1184⟩,⟨Z1948,Z5796,Z1948,Z1948⟩,⟨Z2770,(R Z6774 u4 4),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z441 65),Z4122,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1360,Z5108,Z1360,Z1360⟩,⟨Z2161,Z6072,Z2161,Z2161⟩,⟨(R u124 Z2986 124),(R (R Z6863 u4 4) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4362,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1499 93),Z5268,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),Z6358,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,(R Z7061 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u20 Z1007 20),Z4600,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1757,Z5554,Z1757,Z1757⟩,⟨(R u113 Z2512 113),Z6556,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3542,Z7321,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,Z7492,(R u65 Z24 65)⟩,⟨Z1114,Z4687,Z1114,Z1114⟩,⟨Z1818,Z5612,Z1818,Z1818⟩,⟨(R u113 Z2554 113),(R Z6636 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z262,Z3866,(R Z7667 u108 108),Z262⟩,⟨(R u56 (R u20 Z1214 20) 56),(R Z4844 u72 72),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R u103 Z2013 103),(R Z5956 u4 4),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2832 103),(R Z6812 u4 4),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z507 u76 76),Z4171,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1401,Z5152,Z1401,Z1401⟩,⟨Z2211,Z6154,Z2211,Z2211⟩,⟨(R u124 Z3030 124),Z6918,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u96 (R u80 Z819 80) 96),Z4434,(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨(R u29 Z1565 29),Z5430,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2360 109),Z6428,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3375,Z7180,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,Z7516,(R u65 Z62 65)⟩,⟨Z1137,(R Z4755 u72 72),Z1137,Z1137⟩,⟨Z1848,Z5663,Z1848,Z1848⟩,⟨(R u113 Z2605 113),(R Z6723 u4 4),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z299 u72 72),(R Z3983 u72 72),(R Z7752 u108 108),(R Z299 u72 72)⟩,⟨Z1315,(R Z4888 u72 72),Z1315,Z1315⟩,⟨(R u56 Z2046 56),(R Z5994 u4 4),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z6831 u4 4),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z555,Z4215,Z555,Z555⟩,⟨(R u124 Z1443 124),Z5186,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2243,(R Z6208 u108 108),Z2243,Z2243⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6957,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨Z928,Z4486,Z928,Z928⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5475,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u109 Z2411 109),Z6470,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3451,(R Z7231 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,Z7543,(R u1 Z104 1)⟩,⟨Z1167,(R Z4778 u72 72),Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z5707,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),(R Z6758 u4 4),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z357,(R Z4026 u72 72),Z357,Z357⟩,⟨Z1347,Z5072,Z1347,Z1347⟩,⟨(R u109 Z2116 109),Z6030,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,(R (R Z6849 u4 4) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4251,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1487 93),Z5240,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2306 45),Z6264,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3205 u128 128),(R Z7017 u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z985 u84 84),Z4563,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1734,Z5519,Z1734,Z1734⟩,⟨(R u49 Z2490 49),Z6516,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3510,Z7307,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3765,(R Z7581 u108 108),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1192,(R Z4820 u72 72),Z1192,Z1192⟩,⟨Z1963,Z5802,Z1963,Z1963⟩,⟨Z2780,(R Z6794 u4 4),Z2780,Z2780⟩⟩,⟨⟨Z455,Z4134,Z455,Z455⟩,⟨Z1370,Z5114,Z1370,Z1370⟩,⟨Z2180,Z6082,Z2180,Z2180⟩,⟨Z2990,(R (R Z6867 u4 4) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z708 80),Z4370,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1507 29),Z5276,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),Z6368,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z7084,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨Z1042,Z4615,Z1042,Z1042⟩,⟨Z1761,Z5567,Z1761,Z1761⟩,⟨(R u113 Z2516 113),Z6578,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3568,Z7337,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,Z7501,(R u65 Z28 65)⟩,⟨Z1119,Z4702,Z1119,Z1119⟩,⟨Z1823,Z5620,Z1823,Z1823⟩,⟨(R u113 Z2558 113),Z6660,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z270,Z3878,Z7692,Z270⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z4861 u72 72),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u103 Z2022 103),(R Z5966 u4 4),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z6818 u4 4),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R Z511 u76 76),Z4186,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1407,Z5159,Z1407,Z1407⟩,⟨Z2215,Z6178,Z2215,Z2215⟩,⟨(R u124 Z3034 124),(R Z6925 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4447,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1569 29),Z5438,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2364 109),Z6436,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3392,Z7204,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,Z7522,(R u65 Z66 65)⟩,⟨Z1143,(R Z4761 u72 72),Z1143,Z1143⟩,⟨Z1856,Z5671,Z1856,Z1856⟩,⟨(R u113 Z2615 113),(R Z6736 u4 4),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z321,(R Z3998 u72 72),Z7785,Z321⟩,⟨Z1323,(R Z4896 u72 72),Z1323,Z1323⟩,⟨(R u56 Z2050 56),(R (R Z6002 u4 4) u108 108),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z6835 u4 4),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R Z559 u76 76),Z4227,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1470 29),Z5213,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2249 12),Z6216,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z6975 u108 108),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z932 u84 84),Z4491,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5488,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6478,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3456,Z7240,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R Z7548 u108 108),(R u65 Z118 65)⟩,⟨Z1172,(R Z4800 u72 72),Z1172,Z1172⟩,⟨Z1924,Z5768,Z1924,Z1924⟩,⟨Z2734,(R Z6762 u4 4),Z2734,Z2734⟩⟩,⟨⟨(R Z377 u16 16),(R Z4031 u72 72),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1352,Z5093,Z1352,Z1352⟩,⟨Z2136,Z6046,Z2136,Z2136⟩,⟨(R Z2972 u60 60),(R Z6853 u4 4),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4318,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),Z5246,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z6274,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3209,Z7037,Z3209,Z3209⟩⟩,⟨⟨(R u20 Z991 20),Z4584,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1749,Z5527,Z1749,Z1749⟩,⟨(R u49 Z2499 49),Z6534,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3528,Z7311,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3823,Z7585,(R u65 Z221 65)⟩,⟨Z1197,(R Z4826 u72 72),Z1197,Z1197⟩,⟨Z1971,Z5810,Z1971,Z1971⟩,⟨(R Z2784 u120 120),(R Z6798 u4 4),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u12 Z471 12),Z4142,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1382,Z5125,Z1382,Z1382⟩,⟨(R Z2185 u108 108),Z6106,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2999,(R Z6874 u4 4),Z2999,Z2999⟩⟩,⟨⟨Z722,Z4394,Z722,Z722⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5284,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u45 Z2332 45),Z6392,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3319,Z7089,Z3319,Z3319⟩⟩,⟨⟨(R u93 Z1070 93),Z4620,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1786 u39 39),Z5575,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2521 113),Z6588,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3574,Z7345,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,Z7371,(R u1 Z8 1)⟩,⟨Z1091,Z4667,Z1091,Z1091⟩,⟨(R u103 Z1796 103),Z5589,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2530 49),Z6612,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z249,Z3849,(R Z7636 u108 108),Z249⟩,⟨(R u20 Z1202 20),(R Z4833 u72 72),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1976,Z5846,Z1976,Z1976⟩,⟨(R u56 Z2796 56),(R Z6803 u4 4),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z492,Z4155,Z492,Z492⟩,⟨Z1388,Z5132,Z1388,Z1388⟩,⟨Z2193,Z6134,Z2193,Z2193⟩,⟨(R Z3022 u60 60),Z6903,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4414,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1532 93),Z5298,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2337 45),Z6408,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3327,Z7096,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,Z7506,(R u65 Z34 65)⟩,⟨Z1125,Z4707,Z1125,Z1125⟩,⟨Z1832,Z5636,Z1832,Z1832⟩,⟨(R u49 Z2587 49),(R Z6713 u4 4),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z292,Z3883,(R Z7712 u108 108),Z292⟩,⟨(R u93 Z1287 93),(R Z4870 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2028 103),(R Z5980 u4 4),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u56 Z2847 56),(R Z6823 u4 4),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u12 Z518 12),Z4200,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1412,Z5173,Z1412,Z1412⟩,⟨Z2235,Z6188,Z2235,Z2235⟩,⟨Z3043,Z6949,Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4466,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),Z5448,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2385 45),Z6454,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3399,Z7209,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3713,Z7529,(R u65 Z71 65)⟩,⟨Z1148,(R Z4769 u72 72),Z1148,Z1148⟩,⟨(R Z1866 u108 108),Z5688,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u124 Z2662 124),(R Z6750 u4 4),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4012 u72 72),Z7810,(R u103 Z341 103)⟩,⟨Z1330,Z5061,Z1330,Z1330⟩,⟨Z2067,(R Z6012 u4 4),Z2067,Z2067⟩,⟨(R u113 Z2927 113),(R (R Z6841 u4 4) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z564,Z4234,Z564,Z564⟩,⟨(R u29 Z1476 29),Z5221,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u12 Z2260 12),Z6244,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6984,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u20 Z944 20),Z4507,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5498,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u64 Z2447 64),Z6496,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3464,Z7249,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,Z7570,(R u65 Z129 65)⟩,⟨Z1179,(R Z4807 u72 72),Z1179,Z1179⟩,⟨Z1943,Z5781,Z1943,Z1943⟩,⟨Z2759,(R Z6771 u4 4),Z2759,Z2759⟩⟩,⟨⟨Z429,(R Z4046 u72 72),Z429,Z429⟩,⟨Z1357,Z5101,Z1357,Z1357⟩,⟨Z2157,Z6066,Z2157,Z2157⟩,⟨(R u124 Z2983 124),(R Z6859 u4 4),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4347,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),Z5253,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),Z6353,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3259 u128 128),Z7055,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u20 Z1000 20),Z4596,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1754,Z5550,Z1754,Z1754⟩,⟨(R u113 Z2509 113),Z6548,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3538,Z7316,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7489,(R u65 Z21 65)⟩,⟨Z1107,Z4672,Z1107,Z1107⟩,⟨(R u103 Z1808 103),Z5608,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2551 113),(R Z6630 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z258,Z3855,Z7641,Z258⟩,⟨(R u56 (R u20 Z1208 20) 56),(R Z4840 u72 72),(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨(R u103 Z2009 103),Z5862,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2829 103),(R Z6809 u4 4),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z504,Z4164,Z504,Z504⟩,⟨Z1395,Z5148,Z1395,Z1395⟩,⟨Z2199,Z6146,Z2199,Z2199⟩,⟨(R u124 Z3026 124),Z6909,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z4422,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨(R u93 Z1536 93),Z5306,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2357 109),Z6420,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3339,Z7175,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,Z7513,(R u1 Z42 1)⟩,⟨Z1133,Z4732,Z1133,Z1133⟩,⟨(R Z1844 u4 4),Z5645,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2602 113),(R Z6720 u4 4),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z296 u72 72),(R Z3978 u72 72),Z7739,(R Z296 u72 72)⟩,⟨Z1307,(R Z4883 u72 72),Z1307,Z1307⟩,⟨Z2043,(R Z5988 u4 4),Z2043,Z2043⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z6827 u4 4),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z550,Z4206,Z550,Z550⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5181,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R Z2239 u108 108),Z6198,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3082 124),Z6954,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z908,Z4478,Z908,Z908⟩,⟨(R u93 Z1594 93),Z5471,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2398 45),Z6462,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3434,Z7216,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R Z7539 u108 108),(R u1 Z100 1)⟩,⟨Z1158,(R Z4774 u72 72),Z1158,Z1158⟩,⟨Z1871,Z5697,Z1871,Z1871⟩,⟨(R u49 Z2682 49),(R Z6755 u4 4),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4022 u72 72),Z7835,(R u103 Z346 103)⟩,⟨Z1341,Z5067,Z1341,Z1341⟩,⟨(R u45 Z2095 45),(R Z6020 u4 4),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2939 113),(R Z6845 u4 4),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z581 12),Z4247,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1484 93),Z5235,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2300 45),Z6252,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3169 64),(R Z7009 u108 108),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z981,Z4554,Z981,Z981⟩,⟨Z1712,Z5511,Z1712,Z1712⟩,⟨(R u80 Z2470 80),Z6510,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3505,Z7267,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3761,Z7576,(R (R Z189 u72 72) u76 76)⟩,⟨Z1186,(R Z4813 u72 72),Z1186,Z1186⟩,⟨Z1949,Z5797,Z1949,Z1949⟩,⟨Z2777,(R Z6775 u4 4),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z446 65),Z4123,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1362,Z5109,Z1362,Z1362⟩,⟨Z2170,(R Z6074 u108 108),Z2170,Z2170⟩,⟨(R u124 Z2987 124),(R (R Z6864 u4 4) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4366,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1500,Z5270,Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z6360,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z7063,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨(R u20 (R Z1010 u4 4) 20),Z4603,(R u20 (R Z1010 u4 4) 20),(R u20 (R Z1010 u4 4) 20)⟩,⟨Z1758,Z5557,Z1758,Z1758⟩,⟨(R u113 Z2513 113),Z6560,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3563,Z7332,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,Z7493,(R u65 Z25 65)⟩,⟨Z1116,Z4688,Z1116,Z1116⟩,⟨Z1819,Z5615,Z1819,Z1819⟩,⟨(R u113 Z2555 113),(R Z6640 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z263,Z3868,(R Z7670 u108 108),Z263⟩,⟨(R u56 Z1217 56),(R Z4847 u72 72),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u103 Z2016 103),(R Z5958 u4 4),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2833 103),(R Z6813 u4 4),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z508 u76 76),Z4182,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1402,Z5155,Z1402,Z1402⟩,⟨Z2212,Z6156,Z2212,Z2212⟩,⟨(R u124 Z3031 124),Z6920,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4442,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1566 29),Z5433,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2361 109),Z6430,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3382,(R Z7181 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,Z7517,(R u65 Z63 65)⟩,⟨Z1139,(R Z4756 u72 72),Z1139,Z1139⟩,⟨Z1850,Z5666,Z1850,Z1850⟩,⟨(R u113 Z2612 113),(R (R Z6724 u4 4) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,(R Z3990 u72 72),Z7757,Z300⟩,⟨Z1316,(R Z4889 u72 72),Z1316,Z1316⟩,⟨(R u56 Z2047 56),(R Z5996 u4 4),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u64 (R u56 Z2855 56) 64),(R (R Z6832 u4 4) u108 108),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z556,Z4218,Z556,Z556⟩,⟨(R u124 (R u96 Z1446 96) 124),Z5192,(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨Z2244,Z6210,Z2244,Z2244⟩,⟨(R (R u124 Z3100 124) u128 128),Z6966,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z929,Z4487,Z929,Z929⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5476,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6472,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3452,Z7232,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3725,Z7544,(R u65 Z115 65)⟩,⟨Z1169,(R Z4779 u72 72),Z1169,Z1169⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5754,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2719 113),(R Z6759 u4 4),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z363,(R Z4027 u72 72),Z363,Z363⟩,⟨Z1348,Z5089,Z1348,Z1348⟩,⟨(R u109 Z2121 109),Z6034,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2967 u60 60),(R Z6850 u4 4),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),Z4252,(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u93 Z1488 93),Z5241,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2312 45),(R Z6266 u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3206 u128 128),Z7022,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z986 u84 84),Z4564,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1735,Z5520,Z1735,Z1735⟩,⟨(R u49 Z2492 49),Z6520,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3512,Z7308,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3773,Z7582,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1193,(R Z4821 u72 72),Z1193,Z1193⟩,⟨Z1965,Z5805,Z1965,Z1965⟩,⟨(R Z2781 u120 120),(R Z6795 u4 4),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z459,Z4135,Z459,Z459⟩,⟨Z1375,Z5117,Z1375,Z1375⟩,⟨Z2182,Z6084,Z2182,Z2182⟩,⟨Z2991,(R Z6869 u4 4),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z709 80),Z4374,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1508 29),Z5278,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,(R Z6374 u108 108),Z2329,Z2329⟩,⟨(R u64 (R (R Z3287 u32 32) u60 60) 64),Z7085,(R u64 (R (R Z3287 u32 32) u60 60) 64),(R u64 (R (R Z3287 u32 32) u60 60) 64)⟩⟩,⟨⟨(R u29 Z1044 29),Z4616,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1762,Z5570,Z1762,Z1762⟩,⟨(R u113 Z2517 113),Z6580,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3569,Z7338,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3642,Z7502,(R u65 Z29 65)⟩,⟨Z1120,Z4703,Z1120,Z1120⟩,⟨Z1824,Z5623,Z1824,Z1824⟩,⟨Z2574,Z6676,Z2574,Z2574⟩⟩,⟨⟨Z281,Z3879,Z7693,Z281⟩,⟨Z1254,(R Z4863 u72 72),Z1254,Z1254⟩,⟨(R u103 Z2024 103),(R Z5968 u4 4),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u56 Z2843 56),(R Z6819 u4 4),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z512,Z4187,Z512,Z512⟩,⟨Z1408,Z5160,Z1408,Z1408⟩,⟨Z2229,Z6180,Z2229,Z2229⟩,⟨(R u124 Z3035 124),Z6927,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4450,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5441,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u109 Z2365 109),Z6440,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3393,Z7205,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,Z7523,(R u65 Z67 65)⟩,⟨Z1144,(R Z4762 u72 72),Z1144,Z1144⟩,⟨Z1857,Z5674,Z1857,Z1857⟩,⟨(R u113 Z2616 113),(R Z6737 u4 4),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4000 u72 72),Z7789,(R Z322 u39 39)⟩,⟨Z1324,(R Z4897 u72 72),Z1324,Z1324⟩,⟨(R Z2052 u39 39),(R (R Z6004 u4 4) u108 108),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u56 Z2859 56),(R Z6836 u4 4),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z560 u76 76),Z4228,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1472 29),Z5215,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u12 Z2251 12),Z6220,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6976,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z933 u84 84),Z4492,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5489,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6480,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3458,Z7242,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R Z7550 u108 108),(R u65 Z125 65)⟩,⟨Z1173,(R Z4801 u72 72),Z1173,Z1173⟩,⟨Z1931,Z5772,Z1931,Z1931⟩,⟨(R u56 Z2748 56),(R Z6767 u4 4),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),(R Z4032 u72 72),(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨Z1353,Z5095,Z1353,Z1353⟩,⟨Z2150,Z6050,Z2150,Z2150⟩,⟨(R u124 Z2973 124),(R Z6854 u4 4),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4322,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1492 93),Z5248,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),Z6276,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,Z7039,Z3211,Z3211⟩⟩,⟨⟨(R u20 Z993 20),Z4587,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1750,Z5530,Z1750,Z1750⟩,⟨(R u49 Z2505 49),Z6536,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3530,Z7312,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3830,(R Z7612 u108 108),(R u65 Z226 65)⟩,⟨Z1198,(R Z4828 u72 72),Z1198,Z1198⟩,⟨Z1972,Z5816,Z1972,Z1972⟩,⟨Z2785,(R (R Z6799 u4 4) u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u12 Z472 12),Z4143,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1383,Z5126,Z1383,Z1383⟩,⟨(R Z2186 u108 108),Z6114,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3011,(R Z6876 u4 4),Z3011,Z3011⟩⟩,⟨⟨Z724,Z4399,Z724,Z724⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5292,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u45 Z2333 45),Z6401,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3320,Z7091,Z3320,Z3320⟩⟩,⟨⟨(R u93 Z1076 93),Z4651,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1787 u39 39),Z5576,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2522,(R Z6604 u108 108),Z2522,Z2522⟩,⟨Z3575,Z7347,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z7372,(R u1 Z18 1)⟩,⟨Z1095,Z4668,Z1095,Z1095⟩,⟨(R u103 Z1797 103),Z5593,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2532 49),Z6616,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z250,Z3850,Z7637,Z250⟩,⟨Z1204,(R Z4836 u72 72),Z1204,Z1204⟩,⟨(R u103 Z2004 103),Z5852,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2813 u39 39),(R Z6806 u4 4),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z495,Z4156,Z495,Z495⟩,⟨Z1390,Z5133,Z1390,Z1390⟩,⟨Z2196,Z6136,Z2196,Z2196⟩,⟨(R Z3023 u60 60),Z6905,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 Z755 80),Z4415,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1533 93),Z5301,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),Z6412,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3333,Z7107,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z7507,Z35⟩,⟨Z1128,Z4708,Z1128,Z1128⟩,⟨Z1835,Z5637,Z1835,Z1835⟩,⟨(R u49 Z2589 49),(R Z6714 u4 4),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z293,Z3885,(R Z7714 u108 108),Z293⟩,⟨(R u93 Z1292 93),(R Z4871 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2029 103),(R Z5982 u4 4),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z6824 u4 4),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u12 Z519 12),Z4202,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1413,Z5176,Z1413,Z1413⟩,⟨(R Z2236 u108 108),Z6190,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3044,Z6950,Z3044,Z3044⟩⟩,⟨⟨Z883,Z4467,Z883,Z883⟩,⟨(R u93 Z1591 93),Z5449,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2386 45),Z6456,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3403,Z7212,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z87,Z3715,Z7531,Z87⟩,⟨Z1149,(R Z4770 u72 72),Z1149,Z1149⟩,⟨(R Z1868 u108 108),Z5691,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u124 Z2668 124),(R Z6751 u4 4),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4013 u72 72),(R Z7818 u108 108),(R u103 Z342 103)⟩,⟨Z1332,Z5063,Z1332,Z1332⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6014 u4 4),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u113 Z2928 113),(R Z6842 u4 4),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z568 12),Z4235,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1477 29),Z5229,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2263 u60 60),Z6246,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6985 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z962,Z4508,Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5501,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u64 Z2449 64),Z6502,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3465,(R Z7250 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R Z7571 u108 108),(R u65 Z130 65)⟩,⟨Z1180,(R Z4808 u72 72),Z1180,Z1180⟩,⟨Z1945,Z5782,Z1945,Z1945⟩,⟨Z2768,(R (R Z6772 u4 4) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z434 65),(R Z4047 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1358,Z5105,Z1358,Z1358⟩,⟨Z2158,Z6068,Z2158,Z2158⟩,⟨(R u124 Z2984 124),(R Z6860 u4 4),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z671,Z4350,Z671,Z671⟩,⟨(R u93 Z1497 93),Z5256,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z6354,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3260 u128 128),Z7056,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u20 Z1002 20),Z4597,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1755,Z5552,Z1755,Z1755⟩,⟨(R u113 Z2510 113),Z6550,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3539,Z7317,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z7490,(R u65 Z22 65)⟩,⟨Z1108,Z4675,Z1108,Z1108⟩,⟨(R u103 Z1809 103),Z5610,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2552 113),(R Z6632 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z259,Z3856,(R Z7645 u108 108),Z259⟩,⟨(R u56 Z1211 56),(R Z4842 u72 72),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u103 Z2010 103),Z5868,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2830 103),(R Z6810 u4 4),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z505,Z4167,Z505,Z505⟩,⟨Z1396,Z5150,Z1396,Z1396⟩,⟨Z2209,Z6150,Z2209,Z2209⟩,⟨(R u124 Z3028 124),(R Z6910 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 Z807 80),Z4430,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1553,Z5312,Z1553,Z1553⟩,⟨(R u109 Z2358 109),(R Z6422 u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3372,Z7176,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,Z7514,(R u1 Z44 1)⟩,⟨Z1134,(R Z4751 u72 72),Z1134,Z1134⟩,⟨Z1845,Z5646,Z1845,Z1845⟩,⟨(R u113 Z2603 113),(R Z6721 u4 4),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z297 u72 72),(R Z3979 u72 72),(R Z7741 u108 108),(R Z297 u72 72)⟩,⟨Z1309,(R Z4884 u72 72),Z1309,Z1309⟩,⟨(R u56 Z2044 56),(R Z5990 u4 4),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2852 56),(R Z6829 u4 4),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z551,Z4207,Z551,Z551⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5182,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R Z2240 u108 108),Z6204,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3087 124),Z6955,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z926,Z4479,Z926,Z926⟩,⟨(R u93 Z1595 93),Z5472,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2409 109),Z6464,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3436,Z7227,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3721,Z7540,(R u1 Z101 1)⟩,⟨Z1161,(R Z4775 u72 72),Z1161,Z1161⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5700,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2708 113),(R Z6756 u4 4),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4023 u72 72),Z7844,(R Z347 u72 72)⟩,⟨Z1342,Z5068,Z1342,Z1342⟩,⟨(R u109 Z2110 109),(R Z6022 u4 4),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2942,(R Z6846 u4 4),Z2942,Z2942⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),Z4248,(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u93 Z1485 93),Z5237,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2302 45),Z6254,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3183,Z7011,Z3183,Z3183⟩⟩,⟨⟨(R Z983 u84 84),Z4555,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1723,Z5512,Z1723,Z1723⟩,⟨(R u80 Z2476 80),Z6512,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3506,Z7278,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3763,Z7578,(R (R Z190 u72 72) u84 84)⟩,⟨Z1187,(R Z4814 u72 72),Z1187,Z1187⟩,⟨Z1951,Z5800,Z1951,Z1951⟩,⟨Z2778,(R Z6777 u4 4),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z447 65),Z4130,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1368,Z5110,Z1368,Z1368⟩,⟨Z2171,Z6078,Z2171,Z2171⟩,⟨(R u124 Z2988 124),(R (R Z6865 u4 4) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4367,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1505 29),Z5271,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z6362,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3267 64),Z7082,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),Z4604,(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨Z1759,Z5558,Z1759,Z1759⟩,⟨(R u113 Z2514 113),Z6572,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3564,Z7335,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R Z7494 u108 108),(R u65 Z26 65)⟩,⟨Z1117,Z4691,Z1117,Z1117⟩,⟨Z1820,Z5616,Z1820,Z1820⟩,⟨(R u113 Z2556 113),Z6654,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z267,Z3874,Z7680,Z267⟩,⟨(R u56 (R u20 Z1220 20) 56),(R Z4848 u72 72),(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨(R u103 Z2019 103),(R Z5962 u4 4),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2835 u120 120),(R Z6814 u4 4),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z509 u76 76),Z4183,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1403,Z5156,Z1403,Z1403⟩,⟨Z2213,Z6170,Z2213,Z2213⟩,⟨(R u124 Z3032 124),Z6921,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4444,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),Z5434,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2362 109),Z6432,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3384,Z7202,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,Z7518,(R u65 Z64 65)⟩,⟨Z1140,(R Z4758 u72 72),Z1140,Z1140⟩,⟨Z1851,Z5667,Z1851,Z1851⟩,⟨(R u113 Z2613 113),(R Z6726 u4 4),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z306,(R Z3992 u72 72),Z7761,Z306⟩,⟨Z1321,(R Z4892 u72 72),Z1321,Z1321⟩,⟨Z2048,(R Z5998 u4 4),Z2048,Z2048⟩,⟨(R u56 Z2856 56),(R Z6833 u4 4),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z557,Z4219,Z557,Z557⟩,⟨(R u124 (R u96 Z1452 96) 124),Z5209,(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨(R u12 Z2246 12),Z6212,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6971,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z930 u84 84),Z4488,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5479,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u109 Z2420 109),Z6474,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3454,Z7235,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3726,(R Z7546 u108 108),(R u65 Z116 65)⟩,⟨Z1170,(R Z4782 u72 72),Z1170,Z1170⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5759,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2720 113),(R Z6760 u4 4),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z369,(R Z4028 u72 72),Z369,Z369⟩,⟨Z1349,Z5090,Z1349,Z1349⟩,⟨(R u109 Z2122 109),Z6035,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2969 u60 60),(R Z6851 u4 4),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),Z4314,(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u93 Z1489 93),Z5242,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z6270,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3207 u128 128),Z7027,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z988,Z4567,Z988,Z988⟩,⟨Z1736,Z5522,Z1736,Z1736⟩,⟨(R u49 Z2496 49),Z6524,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3521,Z7309,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z194,Z3813,Z7583,Z194⟩,⟨Z1195,(R Z4824 u72 72),Z1195,Z1195⟩,⟨Z1966,Z5806,Z1966,Z1966⟩,⟨(R Z2782 u120 120),(R Z6796 u4 4),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u12 Z460 12),Z4138,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1380,Z5118,Z1380,Z1380⟩,⟨(R Z2183 u108 108),Z6086,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2992,(R Z6871 u4 4),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z710 80),Z4376,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1509 29),Z5279,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z6378,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,Z7086,Z3317,Z3317⟩⟩,⟨⟨(R u29 Z1057 29),Z4618,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1763,Z5571,Z1763,Z1763⟩,⟨(R u113 Z2518 113),Z6582,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3570,Z7341,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3644,Z7503,(R u65 Z30 65)⟩,⟨Z1121,Z4704,Z1121,Z1121⟩,⟨Z1826,Z5624,Z1826,Z1826⟩,⟨(R u49 Z2577 49),Z6678,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z283,Z3880,(R Z7705 u108 108),Z283⟩,⟨(R u29 Z1255 29),(R Z4866 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2025 103),(R Z5974 u4 4),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u56 Z2844 56),(R Z6820 u4 4),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u12 Z513 12),Z4188,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1409,Z5163,Z1409,Z1409⟩,⟨Z2230,Z6182,Z2230,Z2230⟩,⟨Z3037,Z6946,Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4452,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5442,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨Z2381,Z6449,Z2381,Z2381⟩,⟨Z3394,Z7206,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R Z7524 u108 108),(R u65 Z68 65)⟩,⟨Z1145,(R Z4763 u72 72),Z1145,Z1145⟩,⟨Z1860,Z5675,Z1860,Z1860⟩,⟨(R u113 Z2617 113),(R Z6740 u4 4),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4002 u72 72),(R Z7797 u108 108),(R Z323 u39 39)⟩,⟨Z1327,(R Z4903 u72 72),Z1327,Z1327⟩,⟨(R u103 Z2057 103),(R Z6006 u4 4),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z6837 u4 4),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R Z561 u76 76),Z4230,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1473 29),Z5216,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2253,Z6224,Z2253,Z2253⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6977,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z934,Z4494,Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5493,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2424 109),Z6482,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3460,Z7243,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,Z7553,(R u65 Z126 65)⟩,⟨Z1175,(R Z4803 u72 72),Z1175,Z1175⟩,⟨Z1936,Z5773,Z1936,Z1936⟩,⟨(R u56 Z2749 56),(R Z6768 u4 4),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),(R Z4042 u72 72),(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨Z1354,Z5096,Z1354,Z1354⟩,⟨Z2151,Z6054,Z2151,Z2151⟩,⟨(R u124 Z2975 124),(R (R Z6856 u4 4) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4334,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),Z5249,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z6280,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3216 64),Z7041,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u20 Z994 20),Z4588,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1751,Z5542,Z1751,Z1751⟩,⟨(R u113 Z2506 113),Z6538,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3531,(R Z7313 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3843,Z7625,(R u65 Z232 65)⟩,⟨Z1199,(R Z4829 u72 72),Z1199,Z1199⟩,⟨Z1973,Z5841,Z1973,Z1973⟩,⟨(R Z2786 u120 120),(R Z6800 u4 4),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u12 Z475 12),Z4144,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1384,Z5128,Z1384,Z1384⟩,⟨Z2187,Z6116,Z2187,Z2187⟩,⟨Z3016,(R Z6878 u4 4),Z3016,Z3016⟩⟩,⟨⟨(R Z745 u16 16),Z4400,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5293,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u45 Z2334 45),Z6402,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3321,Z7092,Z3321,Z3321⟩⟩,⟨⟨(R u93 Z1077 93),Z4652,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1788 u39 39),Z5579,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),Z6606,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3577,Z7348,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3593,Z7383,(R u65 Z19 65)⟩,⟨Z1096,Z4670,Z1096,Z1096⟩,⟨(R u103 Z1798 103),Z5596,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2549 113),Z6620,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z251,Z3853,Z7638,Z251⟩,⟨(R u56 Z1205 56),(R Z4837 u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u103 Z2007 103),Z5855,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2827 103),(R Z6807 u4 4),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z502,Z4162,Z502,Z502⟩,⟨Z1391,Z5136,Z1391,Z1391⟩,⟨Z2197,(R Z6142 u108 108),Z2197,Z2197⟩,⟨(R Z3024 u60 60),Z6906,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u80 Z757 80),Z4418,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1534 93),Z5302,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2339 45),Z6416,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3335,Z7165,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,Z7509,(R u1 Z40 1)⟩,⟨Z1131,Z4730,Z1131,Z1131⟩,⟨(R Z1840 u4 4),Z5638,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u49 Z2590 49),(R Z6715 u4 4),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3887,Z7718,(R Z294 u72 72)⟩,⟨(R u93 Z1293 93),(R Z4874 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,(R Z5984 u4 4),Z2030,Z2030⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z6825 u4 4),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u12 Z522 12),Z4203,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u20 Z1415 20),Z5177,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2237 u108 108),Z6191,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3051,(R Z6952 u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u20 Z894 20),Z4468,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1592 93),Z5464,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),Z6458,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3432,Z7213,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3716,(R Z7532 u108 108),Z88⟩,⟨Z1154,(R Z4771 u72 72),Z1154,Z1154⟩,⟨(R Z1869 u108 108),Z5693,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6752 u4 4),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4015 u72 72),(R Z7821 u108 108),(R u103 Z344 103)⟩,⟨Z1333,Z5064,Z1333,Z1333⟩,⟨Z2083,(R Z6016 u4 4),Z2083,Z2083⟩,⟨(R u113 Z2933 113),(R Z6843 u4 4),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z569 12),Z4236,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1478 29),Z5230,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2297 45),Z6248,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6987,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z979,Z4510,Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5502,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u64 Z2452 64),Z6504,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3467,(R Z7265 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z139,Z3759,Z7572,Z139⟩,⟨Z1181,(R Z4811 u72 72),Z1181,Z1181⟩,⟨Z1946,Z5788,Z1946,Z1946⟩,⟨Z2769,(R Z6773 u4 4),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z440 65),(R Z4048 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1359,Z5106,Z1359,Z1359⟩,⟨Z2159,Z6070,Z2159,Z2159⟩,⟨(R u124 Z2985 124),(R Z6861 u4 4),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4352,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1498 93),Z5257,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z6356,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3261 u128 128),Z7057,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u20 Z1004 20),Z4599,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1756,Z5553,Z1756,Z1756⟩,⟨(R u113 Z2511 113),Z6552,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3540,Z7320,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,Z7491,(R u65 Z23 65)⟩,⟨Z1111,Z4676,Z1111,Z1111⟩,⟨Z1815,Z5611,Z1815,Z1815⟩,⟨(R u113 Z2553 113),(R Z6634 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z261,Z3861,(R Z7660 u108 108),Z261⟩,⟨(R u20 Z1213 20),(R Z4843 u72 72),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u103 Z2011 103),(R Z5954 u4 4),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2831,(R (R Z6811 u4 4) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R Z506 u76 76),Z4168,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1400,Z5151,Z1400,Z1400⟩,⟨Z2210,Z6152,Z2210,Z2210⟩,⟨(R u124 Z3029 124),Z6912,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u96 (R u80 Z813 80) 96),Z4432,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨(R u29 Z1564 29),Z5426,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2359 109),Z6426,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3373,Z7177,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3674,(R Z7515 u108 108),(R u1 Z45 1)⟩,⟨Z1135,(R Z4754 u72 72),Z1135,Z1135⟩,⟨Z1847,Z5652,Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R Z6722 u4 4),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z298,(R Z3980 u72 72),(R Z7749 u108 108),Z298⟩,⟨Z1310,(R Z4887 u72 72),Z1310,Z1310⟩,⟨Z2045,(R Z5992 u4 4),Z2045,Z2045⟩,⟨(R u56 Z2853 56),(R Z6830 u4 4),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z554,Z4208,Z554,Z554⟩,⟨(R u96 Z1440 96),Z5185,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2241,(R Z6206 u108 108),Z2241,Z2241⟩,⟨(R u124 Z3093 124),Z6956,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z927,Z4480,Z927,Z927⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5474,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6466 u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3437,Z7230,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,Z7542,(R u1 Z103 1)⟩,⟨Z1164,(R Z4777 u72 72),Z1164,Z1164⟩,⟨(R u109 Z1905 109),Z5701,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),(R (R Z6757 u4 4) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z356,(R Z4024 u72 72),Z356,Z356⟩,⟨Z1343,Z5071,Z1343,Z1343⟩,⟨(R u109 Z2115 109),(R Z6024 u4 4),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,(R Z6848 u4 4),Z2946,Z2946⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),Z4250,(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u93 Z1486 93),Z5238,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2303 45),Z6256,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3202,Z7012,Z3202,Z3202⟩⟩,⟨⟨(R Z984 u84 84),Z4556,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1733,Z5516,Z1733,Z1733⟩,⟨(R (R Z2482 u108 108) u128 128),Z6514,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3508,Z7285,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3764,Z7580,(R (R Z191 u76 76) u84 84)⟩,⟨Z1190,(R Z4817 u72 72),Z1190,Z1190⟩,⟨Z1962,Z5801,Z1962,Z1962⟩,⟨Z2779,(R Z6793 u4 4),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z452 65),Z4132,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,Z5113,Z1369,Z1369⟩,⟨Z2179,Z6080,Z2179,Z2179⟩,⟨Z2989,(R (R Z6866 u4 4) u108 108),Z2989,Z2989⟩⟩,⟨⟨Z696,Z4368,Z696,Z696⟩,⟨(R u29 Z1506 29),Z5275,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z6366,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z7083,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨(R u20 (R Z1015 u4 4) 20),Z4614,(R u20 (R Z1015 u4 4) 20),(R u20 (R Z1015 u4 4) 20)⟩,⟨Z1760,Z5566,Z1760,Z1760⟩,⟨(R u113 Z2515 113),(R Z6574 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3566,(R Z7336 u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,Z7495,(R u65 Z27 65)⟩,⟨Z1118,Z4701,Z1118,Z1118⟩,⟨Z1821,Z5618,Z1821,Z1821⟩,⟨(R u113 Z2557 113),Z6656,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z269,Z3875,Z7689,Z269⟩,⟨(R u96 Z1229 96),(R Z4859 u72 72),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u103 Z2021 103),(R Z5964 u4 4),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u56 Z2841 56),(R Z6815 u4 4),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z510,Z4184,Z510,Z510⟩,⟨Z1406,Z5158,Z1406,Z1406⟩,⟨Z2214,Z6172,Z2214,Z2214⟩,⟨(R u124 Z3033 124),Z6924,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4446,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),Z5436,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2363 109),Z6434,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3385,Z7203,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,Z7520,(R u65 Z65 65)⟩,⟨Z1142,(R Z4759 u72 72),Z1142,Z1142⟩,⟨Z1854,Z5670,Z1854,Z1854⟩,⟨(R u113 Z2614 113),(R Z6729 u4 4),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z308,(R Z3996 u72 72),Z7774,Z308⟩,⟨Z1322,(R Z4893 u72 72),Z1322,Z1322⟩,⟨(R u56 Z2049 56),(R Z6000 u4 4),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z6834 u4 4),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z558,Z4226,Z558,Z558⟩,⟨(R u29 Z1468 29),Z5212,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2247,Z6214,Z2247,Z2247⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6974,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z931 u84 84),Z4490,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5480,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u109 Z2421 109),Z6476,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3455,Z7238,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3729,(R Z7547 u108 108),(R u65 Z117 65)⟩,⟨Z1171,(R Z4783 u72 72),Z1171,Z1171⟩,⟨(R u109 Z1917 109),Z5760,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2731,(R Z6761 u4 4),Z2731,Z2731⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),(R Z4030 u72 72),(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨Z1350,Z5092,Z1350,Z1350⟩,⟨Z2133,Z6038,Z2133,Z2133⟩,⟨(R Z2970 u60 60),(R Z6852 u4 4),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4316,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),Z5245,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z6272,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3208 u128 128),Z7029,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u20 Z990 20),Z4583,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1737,Z5526,Z1737,Z1737⟩,⟨(R u49 Z2498 49),Z6528,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3527,Z7310,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3821,Z7584,(R u1 Z195 1)⟩,⟨Z1196,(R Z4825 u72 72),Z1196,Z1196⟩,⟨Z1969,Z5809,Z1969,Z1969⟩,⟨(R Z2783 u120 120),(R Z6797 u4 4),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u12 Z470 12),Z4139,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1381,Z5122,Z1381,Z1381⟩,⟨(R Z2184 u108 108),Z6102,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2997,(R Z6872 u4 4),Z2997,Z2997⟩⟩,⟨⟨(R u80 Z712 80),Z4386,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1510 29),Z5283,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),Z6382,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3318,(R Z7088 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z1065,Z4619,Z1065,Z1065⟩,⟨Z1765,Z5572,Z1765,Z1765⟩,⟨(R u113 Z2519 113),Z6584,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3572,Z7343,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3645,Z7504,(R u65 Z31 65)⟩,⟨Z1122,Z4705,Z1122,Z1122⟩,⟨Z1829,Z5632,Z1829,Z1829⟩,⟨(R u49 Z2578 49),Z6680,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z290,Z3881,Z7706,Z290⟩,⟨(R u93 Z1281 93),(R Z4867 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2026 103),(R Z5976 u4 4),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z6821 u4 4),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u12 Z516 12),Z4194,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1410,Z5164,Z1410,Z1410⟩,⟨Z2231,Z6184,Z2231,Z2231⟩,⟨Z3038,Z6947,Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4462,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5444,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨Z2382,Z6450,Z2382,Z2382⟩,⟨Z3395,Z7207,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,Z7525,(R u65 Z69 65)⟩,⟨Z1146,(R Z4766 u72 72),Z1146,Z1146⟩,⟨Z1863,Z5678,Z1863,Z1863⟩,⟨Z2628,(R (R Z6741 u4 4) u108 108),Z2628,Z2628⟩⟩,⟨⟨(R Z324 u39 39),(R Z4003 u72 72),(R Z7798 u108 108),(R Z324 u39 39)⟩,⟨Z1328,Z5058,Z1328,Z1328⟩,⟨(R u103 Z2058 103),(R Z6008 u4 4),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u49 Z2895 49),(R Z6839 u4 4),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z562 u76 76),Z4231,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1474 29),Z5217,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2255 12),Z6238,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6979,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z936,Z4496,Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5494,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2435,Z6484,Z2435,Z2435⟩,⟨Z3462,Z7244,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3738,Z7559,(R u65 Z127 65)⟩,⟨Z1177,(R Z4804 u72 72),Z1177,Z1177⟩,⟨Z1937,Z5777,Z1937,Z1937⟩,⟨(R u56 Z2750 56),(R Z6769 u4 4),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z406,(R Z4043 u72 72),Z406,Z406⟩,⟨Z1355,Z5097,Z1355,Z1355⟩,⟨Z2152,Z6056,Z2152,Z2152⟩,⟨(R u124 Z2976 124),(R Z6857 u4 4),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4336,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),Z5251,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),Z6284,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3237,Z7042,Z3237,Z3237⟩⟩,⟨⟨(R u20 Z996 20),Z4594,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1752,Z5545,Z1752,Z1752⟩,⟨(R u113 Z2507 113),Z6540,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3533,Z7314,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z244,Z3847,Z7633,Z244⟩,⟨Z1200,(R Z4831 u72 72),Z1200,Z1200⟩,⟨Z1974,Z5842,Z1974,Z1974⟩,⟨Z2787,(R Z6801 u4 4),Z2787,Z2787⟩⟩,⟨⟨Z478,Z4151,Z478,Z478⟩,⟨Z1385,Z5129,Z1385,Z1385⟩,⟨(R Z2188 u108 108),Z6118,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3018,Z6887,Z3018,Z3018⟩⟩,⟨⟨(R Z746 u16 16),Z4402,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5296,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u45 Z2335 45),Z6405,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3325,Z7093,Z3325,Z3325⟩⟩,⟨⟨(R u93 Z1082 93),Z4655,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1789,Z5580,Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z6608,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3578,Z7357,Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32618 ok32618)
