import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s37580 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 7305577262904345001996) (lf 57349)) (node (lf 8412526040113556504708) (lf 109964249595958) (lf 7969822198936891752496) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 1080949679992766492) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990885) (lf 9298240000213807661152) (lf 1990885) (lf 1990885))) (node (node (lf 1140924423) (lf 3375445) (lf 6493992582353198022670) (lf 1140924423)) (node (lf 1433647) (lf 1135019264605519939) (lf 1153040264211398712) (lf 1433647)) (node (lf 51132727140421) (lf 810743596075876398) (lf 51132727140421) (lf 51132727140421)) (node (lf 1925227) (lf 140754333909014) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 878287698908119056) (lf 7231862349700968775702) (lf 1187857)) (node (lf 1482805) (lf 774698309201002512) (lf 9076861048134287851600) (lf 1482805)) (node (lf 14027399313) (lf 98964502741044) (lf 14027399313) (lf 14027399313)) (node (lf 141303419363537) (lf 1130531063107223622) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14429642899) (lf 1080953531236483100) (lf 9002902910864219226148) (lf 14429642899)) (node (lf 1564851) (lf 1080943083862753296) (lf 1564851) (lf 1564851)) (node (lf 5973385289) (lf 1008918473160097856) (lf 5973385289) (lf 5973385289)) (node (lf 1693418338057388088) (lf 7969741112153366380552) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1335435) (lf 3440941) (lf 7674593209172499939340) (lf 1335435)) (node (lf 3825524745) (lf 109955995164736) (lf 8560181059691454447664) (lf 3825524745)) (node (lf 57730333745223) (lf 8264925065921484406828) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258181) (lf 1130531058946473992) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 3408225) (lf 1153018271159943182) (lf 1155085)) (node (lf 131403519221927) (lf 1008923975214694486) (lf 8560226106682844512324) (lf 131403519221927)) (node (lf 114912724033677) (lf 918829986595995694) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873069) (lf 1130504672680280102) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5435957257) (lf 900827137522073616) (lf 8560172038198548529174) (lf 5435957257)) (node (lf 134702322573477) (lf 7896017190651223769104) (lf 1153055660595642472) (lf 134702322573477)) (node (lf 16309182611) (lf 8855446060660679245876) (lf 16309182611) (lf 16309182611)) (node (lf 9445818464106941382832) (lf 1130537661385048152) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 101165137297544) (lf 918841537910636588) (lf 8781695104366632828964) (lf 101165137297544)) (node (lf 8389107757) (lf 7379481341585722294300) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608356753915930) (lf 1135039055815114816) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224653501) (lf 1153018270757289992) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 9076626823570268815372) (lf 10000343173)) (node (lf 3154485291) (lf 138549404860480) (lf 8781695110963702595632) (lf 3154485291)) (node (lf 110514274869385) (lf 900814488306450476) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 1130533258238197772) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293082253) (lf 3375473) (lf 1153049057485979662) (lf 95118293082253)) (node (lf 3288719377) (lf 123153758814275) (lf 9076897070334237114436) (lf 3288719377)) (node (lf 16040681671) (lf 9298077843139431333934) (lf 16040681671) (lf 16040681671)) (node (lf 69826438324271) (lf 1130531061630828592) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 936845489248256136) (lf 1134986279256612880) (lf 9076545771971115532324) (lf 936845489248256136)) (node (lf 65424633258023) (lf 79170474868752) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106488855) (lf 1080973869248479286) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461493) (lf 1130538762775740532) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 990895282651824268) (lf 900815587818102830) (lf 7231952430489609371686) (lf 990895282651824268)) (node (lf 4362592313) (lf 9297969746852769595420) (lf 4362592313) (lf 4362592313)) (node (lf 8389369933) (lf 963880279876485192) (lf 8389369933) (lf 8389369933)) (node (lf 141304157569248) (lf 7969885227341442498568) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 2617368583) (lf 3227975) (lf 8707800028486463782924) (lf 2617368583)) (node (lf 97318390292621) (lf 1080973874818842696) (lf 9076680890955053170744) (lf 97318390292621)) (node (lf 128107668906121) (lf 9298077842039919706156) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781959) (lf 1130511268542185492) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961448974183116652550) (lf 3391869) (lf 8560172037099036901396) (lf 9961448974183116652550)) (node (lf 97318524526737) (lf 7895909104260166680592) (lf 1153049061244076102) (lf 97318524526737)) (node (lf 62128917192777) (lf 1135002772065714222) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913457) (lf 1107986671322202139) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182981059645083369476) (lf 85766403784732) (lf 8560118002699601379364) (lf 10182981059645083369476)) (node (lf 466997) (lf 8855355968876922372112) (lf 466997) (lf 466997)) (node (lf 135804116164759) (lf 117656200593462) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805928259798) (lf 8559964864919107715080) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 319523) (lf 918833285130903604) (lf 8560226090190170095654) (lf 319523)) (node (lf 97926090784102505085681668) (lf 1080949679992602652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944728738600517712) (lf 9298239989218691383372) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178765) (lf 8781695088973470040072) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286731) (lf 3522845) (lf 6493929530858903093260) (lf 286731)) (node (lf 95668720124038) (lf 117658683621430) (lf 9002839867066505691184) (lf 95668720124038)) (node (lf 15503909063) (lf 8855401011470265925660) (lf 15503909063) (lf 15503909063)) (node (lf 1990887) (lf 1130480481410842632) (lf 1990887) (lf 1990887))) (node (node (lf 9731907719) (lf 3359063) (lf 7674584203072756809742) (lf 9731907719)) (node (lf 61026184060943) (lf 117653516222531) (lf 9076861034940148318264) (lf 61026184060943)) (node (lf 59928551661581) (lf 9297969756748374245422) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 1130504672546062372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361898509) (lf 878297594512916496) (lf 9076536757075279380502) (lf 44531361898509)) (node (lf 29140480991253) (lf 7379481334988652527632) (lf 1153056758496673872) (lf 29140480991253)) (node (lf 123709085556937) (lf 918833285667848244) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856721) (lf 1130538759688732742) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429642899) (lf 1135014318951071772) (lf 8560226089090658467876) (lf 14429642899)) (node (lf 2056371) (lf 774704901438930972) (lf 2056371) (lf 2056371)) (node (lf 15101272279) (lf 117653516222528) (lf 15101272279) (lf 15101272279)) (node (lf 2072827) (lf 9002758780282980319240) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 1153012773467504652) (lf 7158066364012550996100)) (node (lf 3288637449) (lf 112163272884288) (lf 7969930285327948841008) (lf 3288637449)) (node (lf 57729796874309) (lf 7527082324569524437036) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 1130538755527983112) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217805837) (lf 3539297) (lf 9076626824669780443150) (lf 42334217805837)) (node (lf 131403384938639) (lf 1080981571400237142) (lf 1153035866970128452) (lf 131403384938639)) (node (lf 130305886822541) (lf 1080959575597252654) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091597) (lf 1130522264866586662) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 79724190736521) (lf 89619862028304) (lf 8560262110191096102934) (lf 79724190736521)) (node (lf 134702591025317) (lf 810727106220032016) (lf 9076897092324469669996) (lf 134702591025317)) (node (lf 64327403610133) (lf 1135006070600597556) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896691) (lf 1062977062656868379) (lf 16577896691) (lf 16577896691))) (node (node (lf 118759605059720) (lf 1008900880973979692) (lf 9076861023945032040484) (lf 118759605059720)) (node (lf 16980091061) (lf 8264925057125391384604) (lf 16980091061) (lf 16980091061)) (node (lf 1728715) (lf 8265060189303468556360) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345000124) (lf 8707691939896383438856) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 8560172032700990390284) (lf 11074117765)) (node (lf 11745452171) (lf 8456265792) (lf 9076861030542101807152) (lf 11745452171)) (node (lf 128107668906183) (lf 1008900880973955116) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927751) (lf 140754333827084) (lf 7449927751) (lf 7449927751))) (node (node (lf 112710479093893) (lf 3506545) (lf 6789140490831622602772) (lf 112710479093893)) (node (lf 62125695688721) (lf 131949851967555) (lf 8560226107782356140102) (lf 62125695688721)) (node (lf 130855844004038) (lf 1080959575597416494) (lf 130855844004038) (lf 130855844004038)) (node (lf 132507192090799) (lf 1130538758212337712) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10134659219) (lf 107212048416784) (lf 7305703376888051138596) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 1134986279256588304) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 963882476215304246) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706416615604) (lf 6493884492663606050824) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1556630) (lf 1080959579020197934) (lf 9002839861568947552294) (lf 1556630)) (node (lf 1597507) (lf 918820090991263772) (lf 1597507) (lf 1597507)) (node (lf 16980386013) (lf 1080973870188331080) (lf 16980386013) (lf 16980386013)) (node (lf 3187075) (lf 9076689871766028861448) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3375433) (lf 8560262104693537964044) (lf 4765048839)) (node (lf 97318390243469) (lf 109964250038344) (lf 8560181064089500958776) (lf 97318390243469)) (node (lf 8560262138234951729288) (lf 94566456393772) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 1130531059751780372) (lf 1908841) (lf 1908841))) (node (node (lf 9731956875) (lf 3506557) (lf 7969930269934786052116) (lf 9731956875)) (node (lf 97318457409680) (lf 702640715162943504) (lf 1153056757825585222) (lf 97318457409680)) (node (lf 12396716473473078755400) (lf 963869282075590708) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722499121) (lf 1130517868833275972) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 99516339626131) (lf 918823944650850332) (lf 9076626836764408348708) (lf 99516339626131)) (node (lf 499763) (lf 1008885487811330064) (lf 499763) (lf 499763)) (node (lf 1108004270019068054) (lf 1135039055815114806) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986913369) (lf 7305649318299359805448) (lf 7986913369) (lf 7986913369))) (node (node (lf 1400995) (lf 963869282075697204) (lf 9076770953051996094502) (lf 1400995)) (node (lf 125907840344261) (lf 7896107269240841109532) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345441489) (lf 1135024762163740756) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162383) (lf 9076861008551869251592) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 7305649320498383061004) (lf 1204357)) (node (lf 1035923583015338118) (lf 123151745310774) (lf 7674728336952530599984) (lf 1035923583015338118)) (node (lf 1646665) (lf 9298167905236374257692) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 1130493675550572552) (lf 1925315) (lf 1925315))) (node (node (lf 13490069641) (lf 3211609) (lf 8781388847497343172622) (lf 13490069641)) (node (lf 91277957943850287122169894) (lf 123158389325908) (lf 7674737355146901635140) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947084) (lf 918829986595913774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 1130531060825522212) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5435957263) (lf 89619861782544) (lf 8560081966206000955414) (lf 5435957263)) (node (lf 64325255864341) (lf 8264925050528321617936) (lf 9076861052532334362712) (lf 64325255864341)) (node (lf 132506252353737) (lf 963869282075836468) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 1130533262801600592) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14563860629) (lf 783720904101576748) (lf 9076734923155465437220) (lf 14563860629)) (node (lf 4362575925) (lf 7895981168451274506268) (lf 4362575925) (lf 4362575925)) (node (lf 778333) (lf 8456405056) (lf 778333) (lf 778333)) (node (lf 14020088513050675347548) (lf 7231916385199915925512) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 7674638245168773726220) (lf 2483101701)) (node (lf 7046733833) (lf 117658683621440) (lf 9002947953457562779696) (lf 7046733833)) (node (lf 57729259970569) (lf 9297969755648862617644) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 1130494775330652172) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321394720907) (lf 3342691) (lf 7969885230639977381902) (lf 86321394720907)) (node (lf 8781505959783715651726) (lf 117656200593475) (lf 9076770969544670511172) (lf 8781505959783715651726)) (node (lf 8707854109071898132620) (lf 900815588623450158) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368016167116) (lf 1130537658029604902) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 114910844559503) (lf 963849490866397200) (lf 6789149506826970382372) (lf 114910844559503)) (node (lf 9002857885867424759972) (lf 79170474786832) (lf 1153056760912593012) (lf 9002857885867424759972)) (node (lf 102762974726248130400632852) (lf 117653516058678) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 1130538761970434152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1286173) (lf 1135001675037114412) (lf 6789194543922755797030) (lf 1286173)) (node (lf 1564735) (lf 810733698457960476) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 963880277192114248) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529086) (lf 7674728314962298044424) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 7674737324360576057356) (lf 13221798021)) (node (lf 26941055082509) (lf 918844288233209928) (lf 9076897059339120836656) (lf 26941055082509)) (node (lf 128107132035269) (lf 7527172396562072010796) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 1130512367651176462) (lf 6912794663) (lf 6912794663))) (node (node (lf 7526974222789667537028) (lf 3408249) (lf 8560027921910960783380) (lf 7526974222789667537028)) (node (lf 35737416605713) (lf 6346382602065745772560) (lf 1153035867104346182) (lf 35737416605713)) (node (lf 130855441318030) (lf 8855401021365870575662) (lf 130855441318030) (lf 130855441318030)) (node (lf 16040943791) (lf 1130511270958104632) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 783712101566103580) (lf 8707655926492527198244) (lf 14161207443)) (node (lf 35737953558581) (lf 7896107262643771342864) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215052822) (lf 117653516222518) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800663) (lf 8559919828922833928200) (lf 8523800663) (lf 8523800663))) (node (node (lf 6509797393) (lf 95668451393582) (lf 8560172046994641551398) (lf 6509797393)) (node (lf 680003) (lf 1080949679992520732) (lf 680003) (lf 680003)) (node (lf 16980353181) (lf 1080976068271833164) (lf 16980353181) (lf 16980353181)) (node (lf 3318163) (lf 8707800026287440527368) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3375437) (lf 1153049057351761932) (lf 13355786375)) (node (lf 103915460010125) (lf 112163272949836) (lf 7969930289725995352120) (lf 103915460010125)) (node (lf 1679563) (lf 963864886713696300) (lf 1679563) (lf 1679563)) (node (lf 132506789404873) (lf 738672804676984854) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1187983) (lf 3408255) (lf 1153049057888632852) (lf 1187983)) (node (lf 131953275011216) (lf 774698305040252944) (lf 9076770976141740277840) (lf 131953275011216)) (node (lf 12396716473473078722576) (lf 98964502659124) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312604388730732592) (lf 1130534361507938372) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 99516339626117) (lf 85767544659996) (lf 7969876235535350530084) (lf 99516339626117)) (node (lf 516139) (lf 8265105194513416765456) (lf 516139) (lf 516139)) (node (lf 53332287348821) (lf 109956800512064) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986683961) (lf 8707601867903835865096) (lf 7986683961) (lf 7986683961))) (node (node (lf 6778363941) (lf 1080962877555081268) (lf 1153049059096592422) (lf 6778363941)) (node (lf 8412634141899923931268) (lf 900805695837372444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140752589652176) (lf 123153758814292) (lf 140752589652176) (lf 140752589652176)) (node (lf 3522833) (lf 1153055654153191432) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3424553) (lf 1153011673955860492) (lf 1204359)) (node (lf 7046750245) (lf 10939777078) (lf 9076680886557006659632) (lf 7046750245)) (node (lf 40136939708425) (lf 783720897457799212) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 1130511267736879112) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3440987) (lf 9076545759876487626766) (lf 9597722763)) (node (lf 97318524510375) (lf 138546787287107) (lf 9002902928456405270596) (lf 97318524510375)) (node (lf 130305886871749) (lf 1080959575597170734) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016824881924623630630988) (lf 1130538757407031332) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3288473613) (lf 79169334018064) (lf 7305739397988488773654) (lf 3288473613)) (node (lf 93091568025198314593337364) (lf 810727101388193808) (lf 9003074085033454960744) (lf 93091568025198314593337364)) (node (lf 8855446076609772716176) (lf 8265105214304626065460) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419117745) (lf 140754334384208) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12416360585) (lf 94562496806956) (lf 8781623046772594769956) (lf 12416360585)) (node (lf 4094074925) (lf 774704906270769180) (lf 4094074925) (lf 4094074925)) (node (lf 778315) (lf 117656200593472) (lf 778315) (lf 778315)) (node (lf 114852565098911132447113276) (lf 8560081958509419560968) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 9076590794773249785868) (lf 4630618117)) (node (lf 7046897673) (lf 123151745310784) (lf 8707836077074692112432) (lf 7046897673)) (node (lf 57730333745161) (lf 94563637575724) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547845) (lf 1130512367516958732) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093899) (lf 3211631) (lf 1153035863346249742) (lf 112710479093899)) (node (lf 35737416622125) (lf 1135030262339436640) (lf 9076843027138708570180) (lf 35737416622125)) (node (lf 14027415695) (lf 900815591442022446) (lf 14027415695) (lf 14027415695)) (node (lf 9298226494919463764140) (lf 1130511270421233712) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114910844559497) (lf 1008913528579162128) (lf 8560036937906308562980) (lf 114910844559497)) (node (lf 9002857885867424645268) (lf 1134986279256506384) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 8456241206) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 1130538762238869612) (lf 8389566517) (lf 8389566517))) (node (node (lf 103364630315148) (lf 95668450803758) (lf 8560081975002093977638) (lf 103364630315148)) (node (lf 4228309039) (lf 810733700471226396) (lf 4228309039) (lf 4228309039)) (node (lf 6510321693) (lf 109959619182664) (lf 6510321693) (lf 6510321693)) (node (lf 141304224686305) (lf 9002893888271801679880) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1543577607) (lf 3260741) (lf 9002902897670079692812) (lf 1543577607)) (node (lf 90671650296583557193433100) (lf 963880277192015939) (lf 7674728341350577111096) (lf 90671650296583557193433100)) (node (lf 128106595131529) (lf 918828887621337132) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 1130534357884059662) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046286980976582788) (lf 3539321) (lf 8560081965106489327636) (lf 7527046286980976582788)) (node (lf 7583834161) (lf 702640711002193936) (lf 1153040265150922822) (lf 7583834161)) (node (lf 44535388905489) (lf 9298167915131978907694) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946281) (lf 1130531062167699512) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29139004465157) (lf 85766403702812) (lf 7231952429390097743908) (lf 29139004465157)) (node (lf 4362543159) (lf 900799098767605776) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415303) (lf 8456405046) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975031351) (lf 7305577260705321746440) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 158336117080080) (lf 98960543318068) (lf 8560181054193896308774) (lf 158336117080080)) (node (lf 1728707) (lf 918820090991345692) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 8855401037858544992332) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 8560262102494514708488) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3539277) (lf 1153056753933271052) (lf 11208417415)) (node (lf 8707655931444491223180) (lf 1008918479804039244) (lf 1153035866164822072) (lf 8707655931444491223180)) (node (lf 1679437) (lf 9298239971626505338924) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461640) (lf 1130511268676403222) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745222791) (lf 3539327) (lf 1153056754470141972) (lf 11745222791)) (node (lf 7717969971) (lf 7895981161854204739600) (lf 9003056057440805912656) (lf 7717969971)) (node (lf 16174948557) (lf 963869282075672628) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107185) (lf 1130538759554515012) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1252047976952643590) (lf 963877533110681628) (lf 7674737337554715590692) (lf 1252047976952643590)) (node (lf 1564861) (lf 8855446040869469945872) (lf 1564861) (lf 1564861)) (node (lf 6510288983) (lf 1135017065582231616) (lf 6510288983) (lf 6510288983)) (node (lf 7047159865) (lf 6789149491433807593480) (lf 7047159865) (lf 7047159865))) (node (node (lf 810742502000967812) (lf 10939269174) (lf 1153055656166457382) (lf 810742502000967812)) (node (lf 47833655336967) (lf 8855355975473992138780) (lf 47833655336967) (lf 47833655336967)) (node (lf 876647) (lf 9298167937122211463254) (lf 876647) (lf 876647)) (node (lf 3162391) (lf 6051198665889813790732) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 90117) (lf 3440925) (lf 7674512144379207122956) (lf 90117)) (node (lf 1368103) (lf 112155286855734) (lf 8560118009296671146032) (lf 1368103)) (node (lf 14430052551) (lf 1134992876326518812) (lf 14430052551) (lf 14430052551)) (node (lf 1876163) (lf 1080987064327864416) (lf 1876163) (lf 1876163))) (node (node (lf 1140924421) (lf 3391829) (lf 6789140487533087719438) (lf 1140924421)) (node (lf 26941189349415) (lf 1135019269370642508) (lf 9003056044246666379320) (lf 26941189349415)) (node (lf 59928820162629) (lf 7896017207143898185774) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 1130494776941264932) (lf 7449976939) (lf 7449976939))) (node (node (lf 9346855575561) (lf 774708755769425936) (lf 7674584207470803320854) (lf 9346855575561)) (node (lf 31339638579237) (lf 6641611572038928285712) (lf 1153051260938453072) (lf 31339638579237)) (node (lf 16175079633) (lf 900818887158333492) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363505) (lf 1130533262130511942) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1237127) (lf 1080949679992627228) (lf 9076689887159191650340) (lf 1237127)) (node (lf 1564843) (lf 1134986279391297552) (lf 1564843) (lf 1564843)) (node (lf 6510288969) (lf 1080976068271767616) (lf 6510288969) (lf 6510288969)) (node (lf 1693417238545760312) (lf 8560036922513145774088) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1597579) (lf 3457325) (lf 7969741114352389636108) (lf 1597579)) (node (lf 7046897703) (lf 109964249595968) (lf 8707755012281399296048) (lf 7046897703)) (node (lf 48933166964745) (lf 8855220876281263800364) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 1130533257969762312) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740957921293) (lf 3473761) (lf 7969822180245194080270) (lf 24740957921293)) (node (lf 105015240155279) (lf 1008923970718318659) (lf 8707800059272789360708) (lf 105015240155279)) (node (lf 130306155323533) (lf 95663149285422) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091621) (lf 1130511269750145062) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44533509398537) (lf 918823943845543952) (lf 9076680872263355498518) (lf 44533509398537)) (node (lf 134702322573461) (lf 8264952072126085890064) (lf 1153056760107286632) (lf 134702322573461)) (node (lf 1089988771729391762) (lf 9298167918430513791028) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9445818463007429755056) (lf 1108004263508508699) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 118757323341960) (lf 963864889196724268) (lf 9003056033251550101540) (lf 118757323341960)) (node (lf 8389107741) (lf 7527055294175667142684) (lf 8389107741) (lf 8389107741)) (node (lf 1810643) (lf 131949851967552) (lf 1810643) (lf 1810643)) (node (lf 139104664527069) (lf 7231952413996934955016) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11074084997) (lf 3522875) (lf 7305793435686459179020) (lf 11074084997)) (node (lf 11745468587) (lf 138546787147840) (lf 9076843016143592292400) (lf 11745468587)) (node (lf 119311039013063) (lf 918828887084367916) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047274567) (lf 1130534357749841932) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479126669) (lf 3408241) (lf 9076861011850404134926) (lf 112710479126669)) (node (lf 7583703087) (lf 123158389571680) (lf 1153055658179723332) (lf 7583703087)) (node (lf 13624729743) (lf 918829989951537198) (lf 13624729743) (lf 13624729743)) (node (lf 69826438291503) (lf 1130533260654116912) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 936845489248239752) (lf 1135014318145765392) (lf 1153012775078117412) (lf 936845489248239752)) (node (lf 65424633159703) (lf 963849490866372624) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 1135017065582231606) (lf 65426915254295) (lf 65426915254295)) (node (lf 138554908754148) (lf 140753863868443) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12819030159) (lf 900827139535339566) (lf 7305739406784581795878) (lf 12819030159)) (node (lf 4362575921) (lf 810733703289798684) (lf 4362575921) (lf 4362575921)) (node (lf 6241755165) (lf 8855446071655795523656) (lf 6241755165) (lf 6241755165)) (node (lf 17248944352) (lf 8560181037701221892104) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 4764852231) (lf 3260743) (lf 9002947933666353479692) (lf 4764852231)) (node (lf 95119232770189) (lf 1135017065582231619) (lf 1153029269094957112) (lf 95119232770189)) (node (lf 8560262142083443769540) (lf 918828890439909420) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 1130512368053829652) (lf 16577781927) (lf 16577781927))) (node (node (lf 1215997189231337478) (lf 3416479) (lf 1153029266679037972) (lf 1215997189231337478)) (node (lf 132503030849709) (lf 8264843985735028801552) (lf 9076861042636729712710) (lf 132503030849709)) (node (lf 53331750363153) (lf 98960341909556) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856716849) (lf 1130538758749208632) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182981059645553156100) (lf 107212853215260) (lf 8707691955289546227748) (lf 10182981059645553156100)) (node (lf 532537) (lf 9298077826646756917264) (lf 532537) (lf 532537)) (node (lf 135804116066455) (lf 1080987063388209206) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577773782) (lf 6125057697579801018376) (lf 16577773782) (lf 16577773782))) (node (node (lf 417827) (lf 98966985932852) (lf 9076734924254977064998) (lf 417827)) (node (lf 97926681079912863791333380) (lf 1134992876326354972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961617) (lf 1135019264740130892) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195149) (lf 9076842994153359736840) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211553) (lf 6125057699778824273932) (lf 77978150488493595035746308)) (node (lf 126455515504802) (lf 117653516083254) (lf 9076626843361478115376) (lf 126455515504802)) (node (lf 14430036103) (lf 9298122869240100470812) (lf 14430036103) (lf 14430036103)) (node (lf 1892547) (lf 1130481580922486792) (lf 1892547) (lf 1892547))) (node (node (lf 13490004103) (lf 3408215) (lf 7969732108252646506510) (lf 13490004103)) (node (lf 61026049810471) (lf 117660831105108) (lf 9076897063737167347768) (lf 61026049810471)) (node (lf 100344827939109294114947140) (lf 810743598894448686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 1130511269615927332) (lf 1941613) (lf 1941613))) (node (node (lf 1140973577) (lf 810737552788455440) (lf 7305658333195195957270) (lf 1140973577)) (node (lf 64324987412517) (lf 7527055287578597376016) (lf 8707908156658962727000) (lf 64324987412517)) (node (lf 132506252353741) (lf 7896125296833490157620) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856689) (lf 140754334302278) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14429642887) (lf 89620667678748) (lf 8707800041680603316260) (lf 14429642887)) (node (lf 2056363) (lf 774704902110019612) (lf 2056363) (lf 2056363)) (node (lf 14564384969) (lf 123151745450048) (lf 14564384969) (lf 14564384969)) (node (lf 2056435) (lf 9076545756577952743432) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1089541) (lf 3457327) (lf 6789194529629104635916) (lf 1089541)) (node (lf 7046832165) (lf 10939433024) (lf 8560226095687728234544) (lf 7046832165)) (node (lf 44535120437257) (lf 810742496564248620) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 140754333794312) (lf 15906709733) (lf 15906709733))) (node (node (lf 80999653353768227677749252) (lf 3162467) (lf 7305793436785970806798) (lf 80999653353768227677749252)) (node (lf 7010555477762724118670) (lf 1135024764781297750) (lf 8560262135479863541828) (lf 7010555477762724118670)) (node (lf 8707854109071898132676) (lf 1135002771931004974) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091565) (lf 1130531060959739942) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 97316511015053) (lf 79170474893328) (lf 9076861016248450646038) (lf 97316511015053)) (node (lf 134702591025301) (lf 79169132609552) (lf 1153055660864077932) (lf 134702591025301)) (node (lf 64327135043605) (lf 109955995140150) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 1130533264412213352) (lf 16443662547) (lf 16443662547))) (node (node (lf 118759605043336) (lf 1008913530458210348) (lf 1153051257985663012) (lf 118759605043336)) (node (lf 12684992669) (lf 8855220867485170778140) (lf 12684992669) (lf 12684992669)) (node (lf 2056403) (lf 8855355999663247949896) (lf 2056403) (lf 2056403)) (node (lf 9445872513899808129212) (lf 9076626821371245559816) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 9002893890470824935436) (lf 13221601413)) (node (lf 15772016811) (lf 13087260736) (lf 1153051258790969392) (lf 15772016811)) (node (lf 119310502125705) (lf 1080958476085624876) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927719) (lf 1130494775464869902) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835717) (lf 3539313) (lf 7231862348601457147924) (lf 112711552835717)) (node (lf 4362477613) (lf 131954482593904) (lf 8707800060372300988486) (lf 4362477613)) (node (lf 114362766901390) (lf 1135002771931168814) (lf 114362766901390) (lf 114362766901390)) (node (lf 16175194343) (lf 140749299908635) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 774708756574732316) (lf 7674638258362913259556) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 79173293441040) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151174) (lf 1008918473160097846) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513980596) (lf 7305541231908302716936) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1556622) (lf 1080959575597277230) (lf 9076626837863919976486) (lf 1556622)) (node (lf 565315) (lf 85767544553500) (lf 565315) (lf 565315)) (node (lf 15101304989) (lf 1135017065716875336) (lf 15101304989) (lf 15101304989)) (node (lf 3195139) (lf 1153030365385375752) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3408201) (lf 8707836057283482812428) (lf 9597689991)) (node (lf 130304007577765) (lf 112155823800355) (lf 9002902921859335503928) (lf 130304007577765)) (node (lf 8560262142083443769480) (lf 8265105209906579554348) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7584161865) (lf 1130534358286712852) (lf 7584161865) (lf 7584161865))) (node (node (lf 9731956871) (lf 3539325) (lf 8560226080294565445652) (lf 9731956871)) (node (lf 131953275027628) (lf 6420241635954756255760) (lf 8560262142076933308496) (lf 131953275027628)) (node (lf 12396644407632368042000) (lf 1008905279020384308) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129454063665) (lf 1130522266879852612) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537312389) (lf 918820090991370268) (lf 1153022670682914852) (lf 10537312389)) (node (lf 499755) (lf 1080943082922999824) (lf 499755) (lf 499755)) (node (lf 1108004270018969750) (lf 131949851967542) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 7986913337) (lf 7674584199774221926408) (lf 7986913337) (lf 7986913337))) (node (node (lf 1466531) (lf 1008905283517022260) (lf 8707908129171172032550) (lf 1466531)) (node (lf 125907571875973) (lf 8265042150715703230492) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214430691536) (lf 117656200593492) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3244303) (lf 1153051256106614792) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 7674584201973245181964) (lf 1335429)) (node (lf 3288653861) (lf 123158389325878) (lf 7969876242132420296752) (lf 3288653861)) (node (lf 44535120453701) (lf 1008892086894460956) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925283) (lf 1130494775062216712) (lf 1925283) (lf 1925283))) (node (node (lf 900799099506311300) (lf 3277145) (lf 9002749776382260445198) (lf 900799099506311300)) (node (lf 91277957880799342247591950) (lf 131952334995540) (lf 7969885260326791331908) (lf 91277957880799342247591950)) (node (lf 100344827939107644646129676) (lf 95663149203502) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722466349) (lf 1130533259848810532) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44533509398543) (lf 79169333936144) (lf 9076590800270807924758) (lf 44533509398543)) (node (lf 64324987297813) (lf 8855220860888101011472) (lf 9076897081329353392216) (lf 64324987297813)) (node (lf 123709085524113) (lf 1008905279020630068) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419314385) (lf 1130534362313244752) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12416376969) (lf 783720897659125804) (lf 1153035864822644772) (lf 12416376969)) (node (lf 4362575917) (lf 8264916049926136627228) (lf 4362575917) (lf 4362575917)) (node (lf 761939) (lf 1008923970718318656) (lf 761939) (lf 761939)) (node (lf 14020088513050675347516) (lf 7305703361494888349704) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 7969786150348663422988) (lf 4630585349)) (node (lf 3825606665) (lf 117653516083264) (lf 9076734929752535203888) (lf 3825606665)) (node (lf 57730333810761) (lf 810742499382820908) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443613413) (lf 1130500272888872972) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743115) (lf 3195245) (lf 8560181040999756775438) (lf 95117487743115)) (node (lf 8781505959783715618958) (lf 117660831432790) (lf 1153040265016705092) (lf 8781505959783715618958)) (node (lf 8707854107422429315212) (lf 7896107279136445759534) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167084) (lf 1130538757541249062) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 97316510998665) (lf 963877532305375248) (lf 7305658340891777351716) (lf 97316510998665)) (node (lf 9002857885867424759956) (lf 963849490866290704) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974708232082422267924) (lf 123151745286198) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007157) (lf 140754334580840) (lf 2007157) (lf 2007157))) (node (node (lf 1946329101) (lf 1135001672419401772) (lf 7231916401692590342182) (lf 1946329101)) (node (lf 4362592311) (lf 810733699129049116) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 1008916274136907848) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902398014) (lf 7969876220142187741192) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7969885229540465754124) (lf 7231862348606289805445)) (node (lf 59926672416805) (lf 109956800512067) (lf 1153055656837546032) (lf 59926672416805)) (node (lf 114912455598217) (lf 8265042159511796252716) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 1130517865209397262) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046280383705464964) (lf 3424633) (lf 7969741118750436147220) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 6420169578360718196752) (lf 8560262136579375169606) (lf 62126769446957)) (node (lf 1712209) (lf 9298122879135705120814) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 1130512370469748792) (lf 16040911023) (lf 16040911023))) (node (node (lf 945853788350218387) (lf 878297595318222876) (lf 9002803831672416895012) (lf 945853788350218387)) (node (lf 3825655861) (lf 8265042144118633463824) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038389123694614) (lf 123151745450038) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800631) (lf 9076428662987640897544) (lf 8523800631) (lf 8523800631))) (node (node (lf 6510092317) (lf 107214061682734) (lf 9076680881059448520742) (lf 6510092317)) (node (lf 1614019) (lf 1134992876326273052) (lf 1614019) (lf 1614019)) (node (lf 6510338135) (lf 1135019264605585484) (lf 6510338135) (lf 6510338135)) (node (lf 3326211) (lf 9002947931467330224136) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134610055) (lf 3391821) (lf 9076861010750892507148) (lf 10134610055)) (node (lf 130303739076749) (lf 963882476215304259) (lf 8560226100085774745656) (lf 130303739076749)) (node (lf 13758980235) (lf 8855446056262632734764) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 738672810515529750) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745239183) (lf 3441023) (lf 9076861015148939018260) (lf 11745239183)) (node (lf 1466419) (lf 7379472327789397770256) (lf 1153040265822011472) (lf 1466419)) (node (lf 101553901350691461164236816) (lf 900818886352961588) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192107241) (lf 1130537660042870852) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 810733704834072708) (lf 107212853379100) (lf 8560172045895129923620) (lf 810733704834072708)) (node (lf 516123) (lf 8855401004873196158992) (lf 516123) (lf 516123)) (node (lf 48934106603593) (lf 963880277192015936) (lf 48934106603593) (lf 48934106603593)) (node (lf 7852597337) (lf 9002749773083725561864) (lf 7852597337) (lf 7852597337))) (node (node (lf 99517413499013) (lf 1080962874132160564) (lf 9076861025044543668262) (lf 99517413499013)) (node (lf 1026930679425286276) (lf 918820091528314908) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140752589619408) (lf 131949851967572) (lf 140752589619408) (lf 140752589619408)) (node (lf 3178773) (lf 1153056753664835592) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335431) (lf 3457321) (lf 6494001588452941152268) (lf 1335431)) (node (lf 3825606695) (lf 8456265782) (lf 1153029268558086192) (lf 3825606695)) (node (lf 48933703852103) (lf 7527055302971760164908) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876069) (lf 1130512367248523272) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3490139) (lf 6789194530728616263694) (lf 11476770955)) (node (lf 97318524510351) (lf 138551552344148) (lf 9076689904751377694788) (lf 97318524510351)) (node (lf 112713566560397) (lf 1135002771930923054) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016382146554406048989228) (lf 140754334023716) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5435957261) (lf 107212047908880) (lf 7674674279463350894614) (lf 5435957261)) (node (lf 101716973740197) (lf 810727102059282448) (lf 9076861061328427384936) (lf 101716973740197)) (node (lf 5839167571) (lf 8855401024664405458996) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107210014928) (lf 1130531064315183192) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14563844233) (lf 107213926957100) (lf 9002983975657512042532) (lf 14563844233)) (node (lf 4094074909) (lf 6641611578635998052380) (lf 4094074909) (lf 4094074909)) (node (lf 778267) (lf 1080987063388209216) (lf 778267) (lf 778267)) (node (lf 141304224719085) (lf 8781442887394336833544) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 1153018271025725452) (lf 4630683653)) (node (lf 10920724719606016802824) (lf 123158389325888) (lf 9076770958549554233392) (lf 10920724719606016802824)) (node (lf 99135754527527676485877828) (lf 963864884029079596) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 1130517865075179532) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321394720901) (lf 3244399) (lf 8560262105793049591822) (lf 86321394720901)) (node (lf 26941189365777) (lf 1135030259721961539) (lf 1153049061109858372) (lf 26941189365777)) (node (lf 16040730823) (lf 918829987132964910) (lf 16040730823) (lf 16040730823)) (node (lf 9298240007367613317292) (lf 1130512369932877872) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 792713258540826760) (lf 1080953530431176720) (lf 8707610890496253411364) (lf 792713258540826760)) (node (lf 31339772698647) (lf 79173293359120) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587207) (lf 109956800512054) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852433461) (lf 140754334613612) (lf 7852433461) (lf 7852433461))) (node (node (lf 120956816359564) (lf 95668450885678) (lf 9002803832771928522790) (lf 120956816359564)) (node (lf 8523341879) (lf 7896017197248293535772) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 8265105225299742343240) (lf 6241820749) (lf 6241820749)) (node (lf 141304157569248) (lf 9076680864566774104072) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 1153030365653811212) (lf 2617319431)) (node (lf 90673421238059478307651620) (lf 963880284506996808) (lf 7969876246530466807864) (lf 90673421238059478307651620)) (node (lf 128107668971721) (lf 7896125292435443646508) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 140754333843470) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 3187075) (lf 1153018271562596372) (lf 1171471)) (node (lf 7583703057) (lf 7379400270195359711248) (lf 8707908146763358076998) (lf 7583703057)) (node (lf 62128917192781) (lf 1008901982499110958) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 1130533261190987832) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46732801187861) (lf 107212853133340) (lf 7305739405685070168100) (lf 46732801187861)) (node (lf 466999) (lf 918813494458548240) (lf 466999) (lf 466999)) (node (lf 119311441649815) (lf 1008923970718318646) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805928259798) (lf 7231799291609604079624) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 158336117375004) (lf 107214463828020) (lf 9076689888258703278118) (lf 158336117375004)) (node (lf 1613893) (lf 85767544635420) (lf 1613893) (lf 1613893)) (node (lf 6510338137) (lf 8855446073854818779212) (lf 6510338137) (lf 6510338137)) (node (lf 3211529) (lf 8707836055084459556872) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3178833) (lf 6051198666989325418510) (lf 13355901063)) (node (lf 8707709976289488486540) (lf 1080976071694614604) (lf 8560262128882793775160) (lf 8707709976289488486540)) (node (lf 44535388921925) (lf 1135001672554086444) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108541542600) (lf 1130522263792844822) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1171591) (lf 107212852977692) (lf 6125057705276382412822) (lf 1171591)) (node (lf 12148170899) (lf 8264916043329066860560) (lf 9076843033735778336848) (lf 12148170899)) (node (lf 14027432081) (lf 1008905279020466228) (lf 14027432081) (lf 14027432081)) (node (lf 141303419363561) (lf 140754334285892) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10256777044238822162438) (lf 1008895937198424092) (lf 7969885242734605287460) (lf 10256777044238822162438)) (node (lf 1548467) (lf 9298167898639304491024) (lf 1548467) (lf 1548467)) (node (lf 5973401673) (lf 109959619084352) (lf 5973401673) (lf 5973401673)) (node (lf 1693418338862825560) (lf 7231871349203642138632) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1026919682631049378) (lf 4496818230) (lf 1153056755678101542) (lf 1026919682631049378)) (node (lf 12027664485213765386246) (lf 918820094346887196) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 106994141370981130044981282) (lf 1008923972731666518) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211543) (lf 6124985642184786214924) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 155653) (lf 3473693) (lf 7969660049559096819724) (lf 155653)) (node (lf 3691372583) (lf 10939433014) (lf 8707691961886615994416) (lf 3691372583)) (node (lf 15503794375) (lf 85770363371548) (lf 15503794375) (lf 15503794375)) (node (lf 1876131) (lf 1135030259856408672) (lf 1876131) (lf 1876131))) (node (node (lf 4899086345) (lf 3424597) (lf 7231862345302922264590) (lf 4899086345)) (node (lf 26941189316623) (lf 112158642372675) (lf 9076843020541638803512) (lf 26941189316623)) (node (lf 44535388872717) (lf 8264952088618760306734) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1130500274499485732) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973581) (lf 783715955024183312) (lf 7969732112650693017622) (lf 1140973581)) (node (lf 31339638579221) (lf 783705503623921680) (lf 9076897076931306881104) (lf 31339638579221)) (node (lf 15101206673) (lf 8265042163909842763828) (lf 15101206673) (lf 15101206673)) (node (lf 132507191877809) (lf 1130534361642156102) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1761431) (lf 1134996726765027356) (lf 1153030367264423972) (lf 1761431)) (node (lf 2056383) (lf 6420241642551826022428) (lf 2056383) (lf 2056383)) (node (lf 12691792317210438565960) (lf 1135019264605519936) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1024123) (lf 8707610875103090622472) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335443) (lf 3506477) (lf 8781397853597086302220) (lf 1335443)) (node (lf 7046750217) (lf 112161125400640) (lf 9076689893756261417008) (lf 7046750217)) (node (lf 57729259986953) (lf 783720901618548780) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 1130534357481406472) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143965709) (lf 3490145) (lf 8560117990604973473806) (lf 42333143965709)) (node (lf 131404458762415) (lf 1008923977362178134) (lf 9002947964452679057476) (lf 131404458762415)) (node (lf 130306960629957) (lf 963865983540789294) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 1130512369261789222) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5436219409) (lf 918813493921603600) (lf 8560181045397803286550) (lf 5436219409)) (node (lf 103916265447589) (lf 8855247882485865283600) (lf 9076870070726705397868) (lf 103916265447589)) (node (lf 64327403610181) (lf 1008905281033994292) (lf 64327403610181) (lf 64327403610181)) (node (lf 1990771) (lf 1130538760896692312) (lf 1990771) (lf 1990771))) (node (node (lf 118759605059732) (lf 963864884029186092) (lf 9076843009546522525732) (lf 118759605059732)) (node (lf 12685058221) (lf 783712102706954268) (lf 12685058221) (lf 12685058221)) (node (lf 1810635) (lf 138546921832512) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131228) (lf 7305739390291907379208) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 7674728317161321299980) (lf 13221568645)) (node (lf 11611234443) (lf 138551552344128) (lf 1153049059767681072) (lf 11611234443)) (node (lf 128107132035271) (lf 94563637657644) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 1130537656284774412) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552868493) (lf 3441009) (lf 1153056754067488782) (lf 112711552868493)) (node (lf 35737416622097) (lf 1135039058432458864) (lf 1153056757691367492) (lf 35737416622097)) (node (lf 16040681615) (lf 963865983540953134) (lf 16040681615) (lf 16040681615)) (node (lf 13503521126143666995246) (lf 1130534360165761072) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1204243) (lf 89619862372368) (lf 6789194542823244169252) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 1008885487811166224) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 47834326425623) (lf 109959619084342) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135041812513980596) (lf 140754334679156) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12751913102) (lf 1008901984982138926) (lf 8560118003799113007142) (lf 12751913102)) (node (lf 4362543153) (lf 85766202376220) (lf 4362543153) (lf 4362543153)) (node (lf 8389369885) (lf 9298167929425630068808) (lf 8389369885) (lf 8389369885)) (node (lf 141304157569248) (lf 8707754990291166740488) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 2617434119) (lf 3293511) (lf 9076734909961325903884) (lf 2617434119)) (node (lf 130303739125925) (lf 1135017070347386952) (lf 7674737348549831868472) (lf 130303739125925)) (node (lf 7969930299079227113608) (lf 1008900880974118956) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 1130517865612050452) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956875) (lf 3441021) (lf 7969885233938512265236) (lf 9731956875)) (node (lf 132503030849681) (lf 8855139796094808195088) (lf 1153051260267364422) (lf 132503030849681)) (node (lf 62127843385361) (lf 918833285130797108) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695761) (lf 140754334187576) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537312403) (lf 900805692213452828) (lf 8781478931584518651940) (lf 10537312403)) (node (lf 1515700) (lf 918813497277120528) (lf 1515700) (lf 1515700)) (node (lf 1108004270019068102) (lf 1135030259721961526) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 135805928259798) (lf 6493992579054663139336) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1351843) (lf 107214463991860) (lf 1153035864956862502) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 85770363207708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345474265) (lf 1008923970718318676) (lf 141302345474265) (lf 141302345474265)) (node (lf 3244301) (lf 1153049057083326472) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3277089) (lf 6493992581253686394892) (lf 1106053)) (node (lf 1035923583015338118) (lf 117660831105078) (lf 1153022671488221232) (lf 1035923583015338118)) (node (lf 15503777927) (lf 963856090620674076) (lf 15503777927) (lf 15503777927)) (node (lf 1892515) (lf 1130484879457419272) (lf 1892515) (lf 1892515))) (node (node (lf 9731907717) (lf 3424599) (lf 8560027918612425900046) (lf 9731907717)) (node (lf 61026049777679) (lf 123156241842260) (lf 1153055657374416952) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 95661807026222) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478765) (lf 1130517866685792292) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 44531361898505) (lf 810727102260609040) (lf 7305703369191469744150) (lf 44531361898505)) (node (lf 31339638464533) (lf 783705505637187600) (lf 9003056061838852423768) (lf 31339638464533)) (node (lf 123709085556881) (lf 8265060178308352278580) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419347153) (lf 1130522267685158992) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10134659209) (lf 85770363232284) (lf 8781587017975575740452) (lf 10134659209)) (node (lf 1126004373065187498) (lf 7527046286976412385308) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15101272265) (lf 131948912214080) (lf 15101272265) (lf 15101272265)) (node (lf 2056427) (lf 1153012773199069192) (lf 2056427) (lf 2056427)))) (node (node (node (lf 872488965) (lf 3244337) (lf 7231916387398939181068) (lf 872488965)) (node (lf 3825508361) (lf 5637693504) (lf 8707800048277673082928) (lf 3825508361)) (node (lf 57730333745221) (lf 7896017206044386557996) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443580645) (lf 1130481581190922252) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000833945388945089052676) (lf 3195235) (lf 7969876223440722624526) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 1135024762163740739) (lf 8707836088069808390212) (lf 8781505959783715651750)) (node (lf 8117504253868195217548) (lf 95665967857710) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057627309) (lf 1130533259983028262) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 97316511015049) (lf 107212048072720) (lf 1153055655092715542) (lf 97316511015049)) (node (lf 134702322458773) (lf 900799095143579664) (lf 1153056760375722092) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 112155286831158) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 1130534363923857512) (lf 16443662515) (lf 16443662515))) (node (node (lf 237595) (lf 1080958479508570156) (lf 1153052357497307172) (lf 237595)) (node (lf 16980091053) (lf 9297942725255005323292) (lf 16980091053) (lf 16980091053)) (node (lf 2056395) (lf 9298077857433082495048) (lf 2056395) (lf 2056395)) (node (lf 9335178535360133824700) (lf 1153022668803866632) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074183301) (lf 3473729) (lf 9076680866765797359628) (lf 11074183301)) (node (lf 1417261) (lf 918844280247222307) (lf 9076870037741356564528) (lf 1417261)) (node (lf 128106595147913) (lf 1135001672419377196) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798663) (lf 1130500273023090702) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552966797) (lf 3252619) (lf 7674584206371291693076) (lf 112711552966797)) (node (lf 3288702993) (lf 138549404876924) (lf 9002947965552190685254) (lf 3288702993)) (node (lf 130855844003982) (lf 95665968021550) (lf 130855844003982) (lf 130855844003982)) (node (lf 132507192058031) (lf 140749300523056) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161191059) (lf 878296495806578716) (lf 7969786163542802956324) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 7527172381168909221904) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103366625961301253300994070) (lf 1135019264605519926) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 138554908639412) (lf 7674476113383164837896) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 12751913102) (lf 1135002774548742190) (lf 1153022670817132582) (lf 12751913102)) (node (lf 581699) (lf 963856087936057372) (lf 581699) (lf 581699)) (node (lf 16980353229) (lf 963882476215369804) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 7969930263337716285448) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3424585) (lf 9076770938758344933388) (lf 10134560903)) (node (lf 103915728511117) (lf 112161125466188) (lf 9076689898154307928120) (lf 103915728511117)) (node (lf 8560262142083443753096) (lf 8855401020266358947884) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 925801) (lf 1130537656821645332) (lf 925801) (lf 925801))) (node (node (lf 9731956871) (lf 3359103) (lf 8560262109091584475156) (lf 9731956871)) (node (lf 1080961229026328720) (lf 6641602564839673528336) (lf 8707836094666878156880) (lf 1080961229026328720)) (node (lf 12396716465226405969936) (lf 1080962874132054068) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312605488510795824) (lf 1130531062973005892) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12147990677) (lf 918841536836894748) (lf 7305793448880598712356) (lf 12147990677)) (node (lf 499739) (lf 1134986279256752144) (lf 499739) (lf 499739)) (node (lf 1108003719927611542) (lf 138546921832502) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986815065) (lf 7969732104954111623176) (lf 7986815065) (lf 7986815065))) (node (node (lf 1351717) (lf 1008905279020490804) (lf 8781695105466144456742) (lf 1351717)) (node (lf 1026932878649893058) (lf 8855337961075482624028) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 123709823844560) (lf 1080987063388209236) (lf 123709823844560) (lf 123709823844560)) (node (lf 3260687) (lf 1153052355618258952) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 7969732107153134878732) (lf 1597573)) (node (lf 3825524773) (lf 131952334995510) (lf 8560172052492199690288) (lf 3825524773)) (node (lf 48933166964805) (lf 1080949680932519964) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990851) (lf 1130500272620437512) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 3359067) (lf 9076536752677232869390) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 131948912214083) (lf 8560181070686570725444) (lf 91277957943850287122169870)) (node (lf 100344827939109294114897932) (lf 963865983540707374) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 59930162339885) (lf 1130534359360454692) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1140957193) (lf 107212047826960) (lf 1153018271696814102) (lf 1140957193)) (node (lf 93089501971846011145191444) (lf 9297942718657935556624) (lf 1153056759033544792) (lf 93089501971846011145191444)) (node (lf 132505178546321) (lf 1080962874132299828) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419314353) (lf 1130537660848177232) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14563860617) (lf 810742501865848876) (lf 8560262117887677497380) (lf 14563860617)) (node (lf 4362575901) (lf 8855211860285916020764) (lf 4362575901) (lf 4362575901)) (node (lf 761931) (lf 1080981565829988416) (lf 761931) (lf 761931)) (node (lf 14020088513050675216444) (lf 7674638242969750470664) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1409392645) (lf 3522869) (lf 8560081960708442816524) (lf 1409392645)) (node (lf 7046897713) (lf 117660831105088) (lf 1153035865627951152) (lf 7046897713)) (node (lf 48933703852041) (lf 94562295398444) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676933) (lf 1130504670935449612) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787531) (lf 3244397) (lf 1153030365788028942) (lf 112709673787531)) (node (lf 1450033) (lf 1080987066810892384) (lf 8707908145663846449220) (lf 1450033)) (node (lf 8707854109071898083468) (lf 8265042160611307880494) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8855504637150434525356) (lf 140754334040102) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 114908697043081) (lf 1008895936393117712) (lf 7674593222366639472676) (lf 114908697043081)) (node (lf 9002839869819446395028) (lf 1008885487811084304) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726246480931749908) (lf 131948912050230) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566579) (lf 1130534364192292972) (lf 8389566579) (lf 8389566579))) (node (node (lf 85837127663780156267462668) (lf 107213927465004) (lf 7674638259462424887334) (lf 85837127663780156267462668)) (node (lf 4362592303) (lf 7379508363183486566428) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 1080973869248577608) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544365527102) (lf 8560172030501967134728) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1105927) (lf 3195205) (lf 8560181039900245147660) (lf 1105927)) (node (lf 59926672416781) (lf 109964249694280) (lf 1153056756349190192) (lf 59926672416781)) (node (lf 128107668906181) (lf 9298059827641410191404) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 1130531059349127182) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046286980976582794) (lf 3449251) (lf 8781397857995132813332) (lf 7527046286980976582794)) (node (lf 62125695672337) (lf 6641530507245635469328) (lf 8707836089169320017990) (lf 62125695672337)) (node (lf 53331750395977) (lf 963865986225324078) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080995317913796782) (lf 1130517868027969592) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1220629) (lf 810737553593761820) (lf 9076590807967389319204) (lf 1220629)) (node (lf 3825655861) (lf 8855337954478412857360) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 131948912214070) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 7969633025762309292040) (lf 7986798679) (lf 7986798679))) (node (node (lf 6510092305) (lf 98966985687092) (lf 7674737338654227218470) (lf 6510092305)) (node (lf 1630403) (lf 85770363125788) (lf 1630403) (lf 1630403)) (node (lf 8523620447) (lf 112158642438220) (lf 8523620447) (lf 8523620447)) (node (lf 3449251) (lf 9076734907762302648328) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 9076897039547911536652) (lf 11208351879)) (node (lf 6936768500368374268044) (lf 1008918477656555596) (lf 9002947957855609290808) (lf 6936768500368374268044)) (node (lf 1925323) (lf 9298167914032467279916) (lf 1925323) (lf 1925323)) (node (lf 1080992019110461640) (lf 1130493676490096662) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1171595) (lf 3473791) (lf 9076897043945958047764) (lf 1171595)) (node (lf 3691421747) (lf 7527046280379342618640) (lf 8707908152260916215888) (lf 3691421747)) (node (lf 14027432137) (lf 918833285130879028) (lf 14027432137) (lf 14027432137)) (node (lf 141303419363565) (lf 1107993268392067099) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1237015) (lf 963859940924637212) (lf 9002893903664964468772) (lf 1237015)) (node (lf 417835) (lf 9298122862643030704144) (lf 417835) (lf 417835)) (node (lf 5973401685) (lf 1008916274136809536) (lf 5973401685) (lf 5973401685)) (node (lf 7852597305) (lf 1153011673687425032) (lf 7852597305) (lf 7852597305))) (node (node (lf 125906229502117) (lf 1135006073083625524) (lf 1153051258119880742) (lf 125906229502117)) (node (lf 1026932878448541828) (lf 7896125283639350624284) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 843877) (lf 138546921832532) (lf 843877) (lf 843877)) (node (lf 3195157) (lf 6051171644292049518604) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597575) (lf 3375405) (lf 7231871351402665394188) (lf 1597575)) (node (lf 3288653833) (lf 13087260726) (lf 7674737344151785357360) (lf 3288653833)) (node (lf 57729796874311) (lf 783720898799976492) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315726437) (lf 1130517864806744072) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624254603) (lf 3318163) (lf 7969786151448175050766) (lf 13624254603)) (node (lf 105015240155303) (lf 10939777108) (lf 1153030369411907652) (lf 105015240155303)) (node (lf 130305886871693) (lf 95665967775790) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091627) (lf 1130500274633703462) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44533509398541) (lf 900799095143424016) (lf 7969822184643240591382) (lf 44533509398541)) (node (lf 101716973740181) (lf 7527082309176361648144) (lf 1153051262549065832) (lf 101716973740181)) (node (lf 16309215443) (lf 9298122882434240004148) (lf 16309215443) (lf 16309215443)) (node (lf 8892402629997261095088) (lf 1130533263338471512) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14564139157) (lf 918828892922937388) (lf 9076770951952484466724) (lf 14564139157)) (node (lf 8389107765) (lf 783712100693688348) (lf 8389107765) (lf 8389107765)) (node (lf 680011) (lf 1135030259721961536) (lf 680011) (lf 680011)) (node (lf 141304224719069) (lf 9002803816279254106120) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 8560117989505461846028) (lf 4630814725)) (node (lf 10920940896786848202760) (lf 131952334995520) (lf 1153040263674527792) (lf 10920940896786848202760)) (node (lf 119310502125765) (lf 1008900880973873196) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 1130522263121756172) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743109) (lf 3285391) (lf 9002983963562884136974) (lf 95117487743109)) (node (lf 62125695688749) (lf 1135030264486920288) (lf 9076861041537218084932) (lf 62125695688749)) (node (lf 14027382927) (lf 8265060175009817395246) (lf 14027382927) (lf 14027382927)) (node (lf 1957999) (lf 1130517867491098672) (lf 1957999) (lf 1957999))) (node (node (lf 936828446616682632) (lf 1080943082922860560) (lf 8781397866791225835556) (lf 936828446616682632)) (node (lf 65424767508519) (lf 900799095143661584) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232775721031) (lf 963880277192015926) (lf 52232775721031) (lf 52232775721031)) (node (lf 68727329169461) (lf 1130537662861443182) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120958896808084) (lf 95662008434734) (lf 9076590809066900946982) (lf 120958896808084)) (node (lf 8523341871) (lf 8264952078723155656732) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 8855401035659521736776) (lf 8389369941) (lf 8389369941)) (node (lf 17249042672) (lf 1153029265873731592) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 7969930265536739541004) (lf 4764803079)) (node (lf 90673421238059478307651596) (lf 1008916280780783688) (lf 8560172056890246201400) (lf 90673421238059478307651596)) (node (lf 119311039013001) (lf 8265060173910305767468) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911047) (lf 1130494775867523092) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961448974183116652550) (lf 3219847) (lf 7305793440084505690132) (lf 9961448974183116652550)) (node (lf 62126769446929) (lf 7526974222785304559632) (lf 9003056051943247773766) (lf 62126769446929)) (node (lf 53331750395921) (lf 9298239972726016966702) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946225) (lf 1130534360702631992) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46732801122309) (lf 85766202220572) (lf 7674674287159932289060) (lf 46732801122309)) (node (lf 4362543157) (lf 7896125277042280857616) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415255) (lf 1080981565829988406) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577872102) (lf 7305586267904576503816) (lf 16577872102) (lf 16577872102))) (node (node (lf 1297089473536032784) (lf 900827139937992756) (lf 1153030367398641702) (lf 1297089473536032784)) (node (lf 46734412161093) (lf 963856087936139292) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338129) (lf 9298167931624653324364) (lf 6510338129) (lf 6510338129)) (node (lf 3227913) (lf 1153040260990173192) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13356032135) (lf 3211601) (lf 6051207674188580175886) (lf 13356032135)) (node (lf 8707709974640019669132) (lf 1080976068271767619) (lf 9002983986652628320312) (lf 8707709974640019669132)) (node (lf 59928820162635) (lf 810743594062610478) (lf 59928820162635) (lf 59928820162635)) (node (lf 131957033582792) (lf 1130531059885998102) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 11745222791) (lf 734172510832263184) (lf 6493992586751244533782) (lf 11745222791)) (node (lf 16308936883) (lf 8855211853688846254096) (lf 1153049061915164752) (lf 16308936883)) (node (lf 15101206729) (lf 1080962874132135988) (lf 15101206729) (lf 15101206729)) (node (lf 132507192074449) (lf 1130517868967493702) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1252047979033059334) (lf 1008892084880957468) (lf 8560181053094384680996) (lf 1252047979033059334)) (node (lf 1548459) (lf 1008885489824694288) (lf 1548459) (lf 1548459)) (node (lf 53332287332425) (lf 112155823800384) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693418338862825528) (lf 7305658325498614562824) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1026915284114751620) (lf 13086752822) (lf 7231952435987167510576) (lf 1026915284114751620)) (node (lf 12027736542807803314182) (lf 963856087936303132) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892581) (lf 1080981566769725526) (lf 1892581) (lf 1892581)) (node (lf 3277079) (lf 6493920523659648335884) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155659) (lf 3490077) (lf 9002677717688710758412) (lf 155659)) (node (lf 88859811120685952352403462) (lf 5637693494) (lf 8781478938181588418608) (lf 88859811120685952352403462)) (node (lf 127008023060679) (lf 8265105201110486532124) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925351) (lf 1135039055949430896) (lf 1925351) (lf 1925351))) (node (node (lf 9740205138888510980100) (lf 3539285) (lf 7305649321597894688782) (lf 9740205138888510980100)) (node (lf 61026184060967) (lf 117658683621460) (lf 1153049060304551992) (lf 61026184060967)) (node (lf 59928820162573) (lf 8855247898978539700270) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 828752499644497956) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854093) (lf 783705504496336912) (lf 8560027923010472411158) (lf 26939175854093)) (node (lf 64325255864371) (lf 783705504295010320) (lf 1153055658985029712) (lf 64325255864371)) (node (lf 16174948497) (lf 900818889976905780) (lf 16174948497) (lf 16174948497)) (node (lf 141303419347177) (lf 1130537660177088582) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14429642887) (lf 1134992876326379548) (lf 7969930278730879074340) (lf 14429642887)) (node (lf 1466539) (lf 6641602571436743295004) (lf 1466539) (lf 1466539)) (node (lf 123709622509769) (lf 112158642372672) (lf 123709622509769) (lf 123709622509769)) (node (lf 1040507) (lf 8781397851398063046664) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597587) (lf 3522861) (lf 9076545758776975998988) (lf 1597587)) (node (lf 3825606693) (lf 112155286855744) (lf 1153030368069730352) (lf 3825606693)) (node (lf 48933703852101) (lf 810742495222071340) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564549) (lf 1130537656016338952) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217707533) (lf 3514795) (lf 9002839848374808018958) (lf 42334217707533)) (node (lf 131403519221903) (lf 1080981565829988419) (lf 9076734940747651481668) (lf 131403519221903)) (node (lf 121509793800333) (lf 1008901980485582894) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823917) (lf 1130517866820010022) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 82209907429028706310520840) (lf 918841536031588368) (lf 8560226081394077073430) (lf 82209907429028706310520840)) (node (lf 101716973625493) (lf 9297969740255699828752) (lf 1153052362329145452) (lf 101716973625493)) (node (lf 48933972254741) (lf 1080962875072053300) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913395) (lf 140754334449752) (lf 7986913395) (lf 7986913395))) (node (node (lf 972878684649324680) (lf 1008900885470511148) (lf 1153049058962374692) (lf 972878684649324680)) (node (lf 12685058205) (lf 7895990175650529263644) (lf 12685058205) (lf 12685058205)) (node (lf 2056413) (lf 918844280784126024) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345131196) (lf 8560117987306438590472) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 7969876222341210996748) (lf 10000375941)) (node (lf 15772000427) (lf 10939777088) (lf 8781713125362212110384) (lf 15772000427)) (node (lf 114912455614601) (lf 963864884029161516) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986864231) (lf 1130538755796418572) (lf 7986864231) (lf 7986864231))) (node (node (lf 95118293049477) (lf 3482023) (lf 6125057704176870785044) (lf 95118293049477)) (node (lf 62126769446959) (lf 1135039055815114819) (lf 7969930297422576746566) (lf 62126769446959)) (node (lf 16040648847) (lf 1008901980485746734) (lf 16040648847) (lf 16040648847)) (node (lf 16175194347) (lf 1130537658700693552) (lf 16175194347) (lf 16175194347))) (node (node (lf 1543675923) (lf 79173293465616) (lf 7231916400593078714404) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 1080943082922835984) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232641372183) (lf 112155823800374) (lf 52232641372183) (lf 52232641372183)) (node (lf 138554908754100) (lf 140754334695542) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1228942) (lf 1008901980485607470) (lf 8707691956389057855526) (lf 1228942)) (node (lf 11806208975238779568176) (lf 900805692213346332) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101305037) (lf 1008916276150272072) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 9002902895471056437256) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 1153035863212032012) (lf 4764917767)) (node (lf 103915728511141) (lf 109959619084355) (lf 7969885253729721565240) (lf 103915728511141)) (node (lf 8560226109437932765320) (lf 1080958476085788716) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 1130522263658627092) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96216999387275) (lf 3473789) (lf 8560181044298291658772) (lf 96216999387275)) (node (lf 132503030833297) (lf 9297861653864642740240) (lf 1153055658313941062) (lf 132503030833297)) (node (lf 62128917192721) (lf 98961684086836) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695729) (lf 1130512371275055172) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12147925139) (lf 900827138327379996) (lf 9002839860469435924516) (lf 12147925139)) (node (lf 516157) (lf 963849490866536464) (lf 516157) (lf 516157)) (node (lf 972895731106496662) (lf 123153758814262) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986913385) (lf 6789140484234552836104) (lf 7986913385) (lf 7986913385))) (node (node (lf 1368227) (lf 963869287243235380) (lf 8560262118987189125158) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 900805693018800156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345474257) (lf 1080981565829988436) (lf 141302345474257) (lf 141302345474257)) (node (lf 3260685) (lf 9003074032256896827400) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 6789140486433576091660) (lf 1138821)) (node (lf 126455045701766) (lf 123156241842230) (lf 7305793455477668479024) (lf 126455045701766)) (node (lf 8486466154191170060422) (lf 8855446047466539712540) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 1130485978969063432) (lf 1990891) (lf 1990891))) (node (node (lf 13490004101) (lf 3490135) (lf 8707601871202370748430) (lf 13490004101)) (node (lf 91276186993368266130636814) (lf 123151745450051) (lf 1153056756886061112) (lf 91276186993368266130636814)) (node (lf 100344827885064449117683724) (lf 900815587817996334) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930637) (lf 1130522264732368932) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3288473615) (lf 878300893047848976) (lf 7969786155846221561878) (lf 3288473615)) (node (lf 64325255864357) (lf 7895990169053459496976) (lf 9076843038133824847960) (lf 64325255864357)) (node (lf 132505178579089) (lf 918833288486420532) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419347121) (lf 1130531063778312272) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12416376981) (lf 107212853723164) (lf 9002947946860493013028) (lf 12416376981)) (node (lf 1548349) (lf 774704903452196892) (lf 1548349) (lf 1548349)) (node (lf 123159866687688) (lf 138546787287104) (lf 123159866687688) (lf 123159866687688)) (node (lf 2072701) (lf 6789194527430081380360) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3375413) (lf 7305703363693911605260) (lf 1409359877)) (node (lf 7046897701) (lf 13086916672) (lf 8781587024572645507120) (lf 7046897701)) (node (lf 48933166948361) (lf 8264952087519248678956) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241477) (lf 1130484879725854732) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017446539126980612) (lf 3309923) (lf 8560172033800502018062) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 117658683949142) (lf 9002983993249698086980) (lf 8781442908838841073806)) (node (lf 8707800064226900869260) (lf 7527172397661583638574) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127393965) (lf 1130534359494672422) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114908697059465) (lf 963859940119330832) (lf 6494001601647080685604) (lf 114908697059465)) (node (lf 6936804533563976614036) (lf 918813493921497104) (lf 1153055660998295662) (lf 6936804533563976614036)) (node (lf 102762089264516544363790356) (lf 5637668918) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880275) (lf 1130537662458789992) (lf 16577880275) (lf 16577880275))) (node (node (lf 221195) (lf 1080958476085649452) (lf 1153056755543883812) (lf 221195)) (node (lf 16980091037) (lf 783712105525526556) (lf 16980091037) (lf 16980091037)) (node (lf 137453719142602) (lf 918844283602698312) (lf 137453719142602) (lf 137453719142602)) (node (lf 14093884496544902529118) (lf 7305793433487435923464) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 1153029266142167052) (lf 13221666949)) (node (lf 24741897609229) (lf 918844280247222339) (lf 1153052358302613552) (lf 24741897609229)) (node (lf 119311039013061) (lf 94566456229932) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986798631) (lf 1130504671069667342) (lf 7986798631) (lf 7986798631))) (node (node (lf 6346382602072256233604) (lf 3375481) (lf 7969732111551181389844) (lf 6346382602072256233604)) (node (lf 7583703085) (lf 138546921832515) (lf 9076734941847163109446) (lf 7583703085)) (node (lf 130855843971214) (lf 8265105211006091182126) (lf 130855843971214) (lf 130855843971214)) (node (lf 16175194287) (lf 140754334122032) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 783715955829489692) (lf 8560081973902582349860) (lf 12013723795)) (node (lf 1515577) (lf 900799095949033488) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 112158642372662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 7969624018563054534664) (lf 2023543) (lf 2023543))) (node (node (lf 4362313745) (lf 1135002771931029550) (lf 7969876236634862157862) (lf 4362313745)) (node (lf 614467) (lf 1008892084880850972) (lf 614467) (lf 614467)) (node (lf 14832738461) (lf 1008918473160163404) (lf 14832738461) (lf 14832738461)) (node (lf 3260675) (lf 8560226073697495678984) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3539273) (lf 9076842996352382992396) (lf 11208302727)) (node (lf 130304007577741) (lf 112155823800387) (lf 1153030368606601272) (lf 130304007577741)) (node (lf 1663051) (lf 9298122878036193493036) (lf 1663051) (lf 1663051)) (node (lf 860233) (lf 140754333892628) (lf 860233) (lf 860233))) (node (node (lf 11745239183) (lf 3383707) (lf 9076770943156391444500) (lf 11745239183)) (node (lf 131953275027600) (lf 774698304369164304) (lf 9002983999846767853648) (lf 131953275027600)) (node (lf 12396716473473078755344) (lf 1135006070465806388) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 13577312605488242360368) (lf 1130533261996294212) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12147925125) (lf 89620667334684) (lf 7674728330355460833316) (lf 12147925125)) (node (lf 516147) (lf 79173293604880) (lf 516147) (lf 516147)) (node (lf 1777753) (lf 918844280247222336) (lf 1777753) (lf 1777753)) (node (lf 7986815033) (lf 8560027915313891016712) (lf 7986815033) (lf 7986815033))) (node (node (lf 3557138469) (lf 1008913530995081268) (lf 9076843010646034153510) (lf 3557138469)) (node (lf 918844288368394372) (lf 9298059818845317169180) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 140752589652184) (lf 1135030259721961556) (lf 140752589652184) (lf 140752589652184)) (node (lf 3326223) (lf 9076897037348888281096) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138823) (lf 3375401) (lf 8560027917512914272268) (lf 1138823)) (node (lf 2617548809) (lf 138546787147830) (lf 9002893910262034235440) (lf 2617548809)) (node (lf 57729259987013) (lf 1134992876461064220) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990819) (lf 1130504670667014152) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 3391835) (lf 1153011674090078222) (lf 1006739467)) (node (lf 91277957943850287122137102) (lf 138549404860500) (lf 8707755023276515573828) (lf 91277957943850287122137102)) (node (lf 114912724082829) (lf 1008901980485500974) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 1130537657895387172) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361882121) (lf 89619861864464) (lf 7231952421693516349462) (lf 44531361882121)) (node (lf 93091568025198314593337380) (lf 783705508455759888) (lf 8781713156148537688168) (lf 93091568025198314593337380)) (node (lf 132506252353681) (lf 98964502904884) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789224625) (lf 1130538760359821392) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14564139159) (lf 94568939257900) (lf 8707836070477622345764) (lf 14564139159)) (node (lf 8389140541) (lf 9297933718055750565916) (lf 8389140541) (lf 8389140541)) (node (lf 761883) (lf 1135024762163740736) (lf 761883) (lf 761883)) (node (lf 14020088513050138345532) (lf 7969786148149640167432) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 8707655913298387664908) (lf 2483134469)) (node (lf 7046832137) (lf 123156241842240) (lf 8560262124484747264048) (lf 7046832137)) (node (lf 57729796874249) (lf 918828887084285996) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 1130511268005314572) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049483) (lf 3309933) (lf 9076734911060837531662) (lf 95118293049483)) (node (lf 3288719405) (lf 1080987068958376032) (lf 9003056050843736145988) (lf 3288719405)) (node (lf 14027415751) (lf 9298059828740921819182) (lf 14027415751) (lf 14027415751)) (node (lf 9298240007368015970476) (lf 1130504673351368752) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 114910844559501) (lf 1008885487811190800) (lf 7969741127546529169444) (lf 114910844559501)) (node (lf 9002857884217955877012) (lf 1080943082922754064) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400518164) (lf 138546787123254) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566549) (lf 1130537662727225452) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506572181645) (lf 810743601377476654) (lf 7969786164642314584102) (lf 121506572181645)) (node (lf 8523358271) (lf 7527082315773431414812) (lf 8523358271) (lf 8523358271)) (node (lf 8389402717) (lf 1135017065582329928) (lf 8389402717) (lf 8389402717)) (node (lf 115457101795695841518534718) (lf 8707745983091911983112) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 8707754992490189996044) (lf 1006706695)) (node (lf 59926403915789) (lf 963880282359513160) (lf 7305793459875714990136) (lf 59926403915789)) (node (lf 119310502109321) (lf 900814491930394668) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 1130533258372415502) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046286980775231620) (lf 3506553) (lf 6789194534027151147028) (lf 7527046286980775231620)) (node (lf 4362477585) (lf 702640710331105296) (lf 8781623065464292442182) (lf 4362477585)) (node (lf 62127843418185) (lf 8855446057362144362542) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 1130522266074546232) (lf 1974385) (lf 1974385))) (node (node (lf 29139004465171) (lf 89620667088924) (lf 1153018272636338212) (lf 29139004465171)) (node (lf 4362543159) (lf 9298059812248247402512) (lf 4362543159) (lf 4362543159)) (node (lf 119311441748119) (lf 138546787287094) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 9076437670186895654920) (lf 7986667575) (lf 7986667575))) (node (node (lf 158333969596432) (lf 98966985769012) (lf 7969885243834116915238) (lf 158333969596432)) (node (lf 1663171) (lf 900805692213428252) (lf 1663171) (lf 1663171)) (node (lf 8523604055) (lf 8265105227498765598796) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 1153035862943596552) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3490125) (lf 1153055654421626892) (lf 13355835527)) (node (lf 8707709976289488486564) (lf 1008918473160097859) (lf 9076734934150581715000) (lf 8707709976289488486564)) (node (lf 1663115) (lf 1008900882987483180) (lf 1663115) (lf 1663115)) (node (lf 131957033582820) (lf 1130500273559961622) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11745222795) (lf 3506559) (lf 1153055654958497812) (lf 11745222795)) (node (lf 3691405331) (lf 774698306382430224) (lf 8781695128555888640080) (lf 3691405331)) (node (lf 15101206733) (lf 98961684168756) (lf 15101206733) (lf 15101206733)) (node (lf 132507192107217) (lf 1107993268728021060) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1252030384766599174) (lf 963856087936163868) (lf 9076680879959936892964) (lf 1252030384766599174)) (node (lf 94905178124558540946620442) (lf 963849493550907408) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287348809) (lf 1080973869248479296) (lf 53332287348809) (lf 53332287348809)) (node (lf 7852466233) (lf 6494001586253917896712) (lf 7852466233) (lf 7852466233))) (node (node (lf 125906229436549) (lf 1135014320561684532) (lf 1153052357631524902) (lf 125906229436549)) (node (lf 1630279) (lf 8265060165114212745244) (lf 1630279) (lf 1630279)) (node (lf 827427) (lf 8855446079352376918102) (lf 827427) (lf 827427)) (node (lf 3277077) (lf 1152999579327774732) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204363) (lf 3391789) (lf 7305658327697637818380) (lf 1204363)) (node (lf 7046832167) (lf 109962102112320) (lf 7969885249331675054128) (lf 7046832167)) (node (lf 44535120453641) (lf 7895990184446622285868) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852597349) (lf 1130522262853320712) (lf 7852597349) (lf 7852597349))) (node (node (lf 909820592747806859) (lf 3375457) (lf 9076590795872761413646) (lf 909820592747806859)) (node (lf 97318524477583) (lf 8456405059) (lf 7969930296323065118788) (lf 97318524477583)) (node (lf 130306155323589) (lf 900815587818078254) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873101) (lf 828753594659684379) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3288473609) (lf 900799095143686160) (lf 9076626829067826954262) (lf 3288473609)) (node (lf 134702591025331) (lf 810727103401459728) (lf 9076897090125446414440) (lf 134702591025331)) (node (lf 14430134419) (lf 963869284760207412) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107209818288) (lf 1130534362850115672) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14564139145) (lf 918828887084392492) (lf 8707908128071660404772) (lf 14564139145)) (node (lf 4094009373) (lf 783712101364776988) (lf 4094009373) (lf 4094009373)) (node (lf 614427) (lf 123153758814272) (lf 614427) (lf 614427)) (node (lf 141304224653533) (lf 9076590792574226530312) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9463472261) (lf 3473723) (lf 9002839847275296391180) (lf 9463472261)) (node (lf 10920940896786848186376) (lf 131948912074816) (lf 8707908134668730171440) (lf 10920940896786848186376)) (node (lf 128106595147973) (lf 94566456148012) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 1130531059214909452) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787525) (lf 3342703) (lf 9076770939857856561166) (lf 112709673787525)) (node (lf 4362477615) (lf 123156242088032) (lf 1153051260133146692) (lf 4362477615)) (node (lf 16040730767) (lf 8855355985369596788782) (lf 16040730767) (lf 16040730767)) (node (lf 69826572574767) (lf 1130522265537675312) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 936845489248256140) (lf 1134996725959720976) (lf 9002758795676143108132) (lf 936845489248256140)) (node (lf 65424767508503) (lf 918813493921579024) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254343) (lf 1008916274136809526) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576181) (lf 1130538762373087342) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 120958896808076) (lf 107214061174830) (lf 1153018272770555942) (lf 120958896808076)) (node (lf 1564847) (lf 8855247889082935050268) (lf 1564847) (lf 1564847)) (node (lf 6241820701) (lf 9298122893429356281928) (lf 6241820701) (lf 6241820701)) (node (lf 17249042656) (lf 7674737322161552801800) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 1543626759) (lf 3211591) (lf 8560226075896518934540) (lf 1543626759)) (node (lf 97318390292645) (lf 1080973869248479299) (lf 9002893914660080746552) (lf 97318390292645)) (node (lf 128107132035209) (lf 8855355984270085161004) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 1130500273425743892) (lf 16040911015) (lf 16040911015))) (node (node (lf 1215980696489771014) (lf 3375485) (lf 7969876226739257507860) (lf 1215980696489771014)) (node (lf 91882494649641645491191824) (lf 702640712344371216) (lf 9076843028238220197958) (lf 91882494649641645491191824)) (node (lf 62127843418129) (lf 1080959576537169966) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856913489) (lf 1130537659237564472) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10182981046450943836164) (lf 89620667170844) (lf 7969822192339821985828) (lf 10182981046450943836164)) (node (lf 4362543157) (lf 8265060158517142978576) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164807) (lf 1135024762163740726) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577872086) (lf 7674521149379438624776) (lf 16577872086) (lf 16577872086))) (node (node (lf 158336117374992) (lf 918833290969448500) (lf 7969930279830390702118) (lf 158336117374992)) (node (lf 97926681115943860034904130) (lf 1008892084880932892) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510288977) (lf 1008918475173527628) (lf 6510288977) (lf 6510288977)) (node (lf 3326217) (lf 8707908112678497615880) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3244369) (lf 6125057700878335901710) (lf 1122313)) (node (lf 8707709976289488437388) (lf 1080976073842098252) (lf 9076770962947600744504) (lf 8707709976289488437388)) (node (lf 59928551710789) (lf 810743594733699118) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957033566408) (lf 1130537656955863062) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1433743) (lf 702640711203520528) (lf 6789140491931134230550) (lf 1433743)) (node (lf 1089970077883973778) (lf 9297933711458680799248) (lf 8781713142954398154832) (lf 1089970077883973778)) (node (lf 16174948553) (lf 1135006070465888308) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074417) (lf 1130522267014070342) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237139) (lf 1008913529384468508) (lf 8707755005684329529380) (lf 1237139)) (node (lf 2056381) (lf 9298239956233342550032) (lf 2056381) (lf 2056381)) (node (lf 6510288981) (lf 963882476215304256) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338862694456) (lf 7674593206973476683784) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1026919682161262724) (lf 109962102112310) (lf 7305739412282139934768) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 1008892084881096732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925349) (lf 1135024762298269782) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 7231790286609372577804) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p37580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x475602a94831ed601c4036806f22f2440c89a91d528f152168c39463231e1dd40cf915ca8f751ec7b594838216422403a8225226952061368261071951fe14e918ea8fb06648ae547ba2de01c48bc841700de44d4036910323aa0154a3cc22322ba51de0cf8199230e43342a0814702f151d630786d4a8e71acca38c60f0e8551be1e586270a4a0f92a36c777231d4f861ea844127c151ae0799088a8d31ca431c8618a8cf149c1f25465a8be5186a30817aa8c718e49f1534987a64d22018c031005a404a0bcc3cd07fe05e4a30c37b10c5517e326854907fd51763308071081d516e01f81292855516602f8178a8af18b433d481181ba2044a2ac8cd0fd5514e30a860928a3156c207437b917a1ff219cc5050bd90cd619c837b0669513e2018564a72701f49c9544d830a15a2a25c5030be11146228862f0ce95126a238cff0742309aa23c39707220e4c618474d83ca01240fc474788e2132a35dc74d0c021d1a35bc6bb0bfe1adaa22c5ef08ba17c2a21c5c90a2251063dc85f0a87f1e142e080a7092a1a5ca1ec25d2877239c411c8c7104550e639c873b1b1d209e4288826a86f18f410054358d0a1b52a19c099019d50c61bc81caa83b50742f6542f81ea00a2108c3bf0421053e0a7838ca85b17f42ff86d4a68f0a543c39346a3ab190c32291d4a857026406954298f121efa3b1c7290e911d7e3af86090ec548be916922f0db248aa9b4d3690b5d509e25483f4a84b079c3318210a847171c2f654218bda507e2d284c8a83b0f4c2e383f4a837172c2f6541991f2210e1bb88511085505e1a4941591e620e646a8838a8270f4c31c83f4a82309dc13f824501a14e861df93a0a81f026406853e5a7ca48aaa06c1e9048a00a2a05c0ed0281502600d8618a80f1944a02c3cd07f90fb61e983ec854b0a9436a528ba5161dd43b9927ea5174a2c3bc9312a80704848325401879a01a41ff53ff8242045482f53fd8ed61da493d53fb83ce197c30c47d190261f4443284008aaf05442ab8522a7f3197c037820ca7ef4fdc5938737163d4fde39c873b16d94fd646e87da905b233441653f3a7aa21ea9f8c85d11b61f62476c8ed11de22029f7cec70ece3b229f6cf1527d71d9c78b53e98a5a4f9e472888591aa22129f2d2310ece48ca9f1c3d308ae4f8602283f2a7a318643c5872f0b5d036631986f50f361ac406c84a509324f429efc6530ced4f761da83c691a723943bf87d58faa234a9edc3970f254f662db8790a7af0f2c1f153d591b621723c9c7850f254f4e08a8121023e40c23c8c7850f211276329867481b3036437a86330f361ac43cd86f50f7617949d68633093a4f463a180d58f16035206cc6f50c661e6c35887bb0b8e03629e7c3cb0c4210a41f153cd88e212b206cc5ed0f75035639585ae801f035400780d8892b0e8434b8796891f123c2ca8494a79716cc2be85e0a687170434793428f5717343d553c98f121ea43d587290c66186285ec1e5008618ec19481fea153013c1f750a78a3e1f3625e85668f97002c3e687ca892f027424b80d2a14b4cfc44f50a38cd2199485290a7217e428c2b187610eea1ca485e50a78cca1de43b990a9214e158c14e53c78c5e0fb29e2c6310cf14f0e0f3820ea7831c5c222867ca77f156420753bd83ce196410653bb8e2a18b433b53b98cc20a72938d3b924e249cc3b69276a7734ee4975877125f54ee63bc876f25e1429685290bb0ede428a852c7710eda42929dac3d327694ede1e981e500a200a29dac3f509ea0fca3fac8dd0fe94ece31e805107e14ec644e885aa75f1c5c177429d8e521d8214cc29d05320e32449c8bd11254eb62e3847109ee12b29d5c4bd09760ac29d4c5c50b7231d29d3c663041d4e960f382108a1314242f653378b964cda9d1c0ff05614e8607f81caa73f079c33282108fcb23343f2539d90b24e6e45e87f6916b233445a48358e521d0a3ebc7d710694e66386870f0e0e48aa9cbc7890f554e5646e8854a72719941075391916a233442b488991de222240fc8e3103d223e453888ea71f1f54446538d8b9a12ca448c85511ba2242066c5cf01994e2e41988d510054e262fd933ba676214a9c3c18503514e0e2e89382a70b0b741638b08a7070ebc0df53818e720e743ca537f8d0a1aca9bbd3770dd94df612182aca6f7195433a467f8bfa1d7233ec67d0bfa19fa9bcc6ef26ef23b447788c0a6b70e7c9ad5375a67e237a9b6c39b26d94dce0f481eb0719053e0a78028a6e3090c13d536f8f120eb435787aca6971e149a5431d83460c740d4536d8f0a171439c8794a69b0ecc9a6480191c620029b5d353078d31561cb839318a94da60a881c8a6cf2124418c8e310614d961eb83d90b5d4d8e17a8318a6c315d428d8530a6bf146c2a75341a6821bc29aec69104b94d6e2e286910f2d4d661cb839517dd4d5e12183a507194d563c2835f0e720f1c3c9935391c221229a8c3a702da06f29a7c3b50766323a9a6c2f506914d2e2e28794a69318e41f9480f91b6203a455c8f9078e213e3eb884e8f931f2445585faa68f1ed447a882b918e20aa9a2c295118220a647788288293052401453438dda1e5c9a0c8c311c3238c470533f91de23b299ec3a504ed4cee46d88aaa67323b44778846819b033499bc3ab037d4cd630785ff075e17440de87ad02da1d22999c4750991) (ReplayFast.packedGroup 6 0x5f68c480091ed605f4a13917882bf00e40a385270366057a003c063079a15041ff817910c2001c46687eb01b9509ea1381932205509ea4691350ca201a4a3b431d87a60fca0bed15d02fa186c18e846108b2461c8b7862523161dc48c991910e0e509a18ec67b0cb24e220bed15d02fa440c18e8461230e523489a94a18436452c3bb87712326463c8c894958e2a520631694278caa19da1f1c76b231d05f60be901322ba45e41e68067291a44d4328938908c211648c3916f0a8200e41ff885f11ba21541f1946f0912463c10d918b0c5a452c38586770caa52929c4c67d295a3a3689a915d10b7086c8a5417da2ba45e41e6803f291a44d410d914b0266024c2308459230e45bc0be9103031a433401d852707ca1d8e42a88dd00d252aa0bec65100d20f3419d854102fa0ffa327c76b23210c760ca831d230e46443bb865529290c760ca8771230d020632c803188b2524a004d189001200c4040865728d645bc31294a72315053e2d48564806345e402e8081020201fc746811f229600c489a810b022a42248098099063a509c8c894b70c9e440c305860d23261c5433e82ef05e2053c232431d844245748bc805d063a52f218fc31f05360e32327c61b295d0c7630d831c87fb0a04362431d8caa0ff433d918b08aa18948b7426d88e21332040c0812961020e341869a8103020c0808031226a078410e914b0102195ca35916f04da464432794a102164224a60918723220a9c8c694af079618b4315918f23161c9ca378683271109b6040946b22de00c489a821d229608848ae807f07fa4efc8c591870ec6216c44e88af094e4efca35916f0796195c0f0810104da0a8c153918d0c961c941b287612902158c18e426d82025302040c031226a08748a5822122ba0204080807f1d1a45e40859089013252cc8c894b7220652fc8c987150cfa52ec17882ef08ca182c306814f84da0984151804b029d5306a5682eea97f45e4a5ed191296e065c88154b7879a0d0c2a4945f02fb218c45e87fd02f952ce8bc821d22960ff48c594b7230e52f4a5954bb8cee19f43178464a9033a34a4094baa97b06143af54b38caa19441e681e122061504a5954b7844245740cb91030ca208848ae819d219a051ca5b54bba95a0bc2a5cc58b0ec152de0bc94b58a721d7aa58c11520255286224949da95a19f2a28c65707aa1124a28549b853e4ef2018c031277a0a7c253c10b2111126e253849b0b5d526631794a0a77f0f5432a8449277d520e8c685f78c925012018c11f229500268c480090c36523489a821d229600c432b946b0cee45bc3858625231500c6a139191291a44d410e914b0442457402d861b00fe45e42fb94a70e161824305867d006208748a5822122ba17dc385867d0c3611548b78627231e52748c945f7a322016c30d85f70bea3a348c586230c4a463c8b794af0c12520c8c3947b10ca217444e88db10261f64a4d94ad2931526e8c8805b0686440c043802f031e4332a4cc2070502464c3e187bd05de521e2e48338a9070f4c22a867d0e924f1c3a1871507521eaaa13c65507fa462c311918f27eb1ca43ae491d80ba51ea004c009231122b602c93f48013002431588ad0cae526a456c00907fa4644315807f22f20174a53860b0cb244d410e914b0e1619f4a418031a30e1194a3d885d11b61f64043802b284e00c23f7c8dd115a17ea1fec62b0caa19dc385914b043a4f0c89a400987fa195c0049187123a4644a4391350fde19dc3168769231d521ea4283fc923b51ac8b78033230e521489a805b0442457448e8762a90b195c9e1546b8cae10fca4953f5806651bc48ed3f5010d00261fe865707aa462c224840f0cf619f4a2b855b0ab21814317918f220646448b7872700b20f2c004820d226a1fbe10e94ad2295002636b82810d9e463434186470d8a22e445f88dd108a22b43f785fb00122474070946a87fb45e48c583fd22ba523489a94850c1217f43298655231a1a0c8c8865103c201741e69483230e51ec42f885d11ba236c45687d90bf6021c393802f231e43341958748a9070174a459482a90b462ca429187291a44d410e914b00ba52c4a4691350ca2078402e83cd290e021c01790cd293252ce1ff885f11ba22b4392875ca90f0f343ed87df11ba211445688670e4a521c1ff54b1a32251ec42e88db0fb2021c019916f0c5e52be33b94ad8e2a464aa3cc05d079a1504a3c83fea957217ca035485a916523489a805d2907520c04347258c021c9433b85fb0dfe5212a3cc85d10c6236c45e87d90ffa021c002817a87fb45e402e83cd044208cc89a914b03ce19641069479053e0a048c690890c920ff442e886111b623343ec87eb01c2000c04354a98c5619daa53c62b293552963b89190a9471a1435a54a1887e19d2a4cc541293152261e99488a93f1c1c33b5471a8e21ac2a4dd49b0ced52763cd8742a9371c1c8c95499831e440aa4bd1910ed25256a2b918ea92718bc33d4763879600cc1f2946f0a4e1d8c8c7832b219952462638140a7eb4fd442a548f806651ba3b1c03328de463c3168762a913013ca44548d8cb24f0aa45c02b006645bc1e9862f291311541f954878a721d82a42c6832319520e3ef884510ce501aa3dc3cd0c9a14fc1ff547985424ef28ead47b23aa51e47b5807122f21084a42547982161094844807722f1)) (q (ReplayFast.packedGroup 6 0x1f4600280090fa251848c3877928f951863e8819b000920564228814a84f1dbc8c886630aba51fa9c9d0132313025c06f47d1801245e432180050fa24624210819328ee440a9c4c1b3015946263e8918b0009422623884b09ed7196c3ad48ad825a422242ec68526651f463e894608fbf1de48c347d1a2ba00248bc80050fa2105c8b7946323111f46002946522ba43348bc8005028e1f448c887df226a1fae03793a68fbf088c00447d1879a509a107c5a90ad900167b5800500ba1f448bc400580123dac112913503ce4e4c002417b85020382002c0091ed645e42128225226a079c0bd914b000a01e4104948310c223343f5817b229600247b58225226a01e40f38209053e4224140810b01c500160048f6b22f2109432183cd044a44d488187df00ea422410791870a820ffc42e88db02161f640bc8005010d083e0049103041e43347b5823911591f7e88180091ed6089489a93a723221f7c3b69186a3ab11c426447df9ed6002411c915d293a083e0048f6b22f2089489a802f041e01d484491d50fbe46428eac0091ed610942a491d527111f7e0048f6b084a089489a81e702f6452c331820b2906217446d87d90fbd083e7b58009044a44d40f3817b2296528410753a783ce4e9a441c8e31105519e1e5862128cd51b61e6946ca8c351848c354a581aa16bc0a8852287cb0f2c1f254a18412197c14f84cea93b067486654838542520a8ead1d5001151fe004877528fd522e3219404a90b52140045461a8c20022a42c76d232103de07b8028a8db15041ff54618ef245728c4c775231d1f4602d87d103ce44d2446c54b0b42223446a8898915b06748ae47d180b64e4c89a417d8ede46420bdcf6b046e0022040c14702f500260048411010246240be91870cae515c8c788ad0012104404091890cae19ec300875c82fb05f43e8819f1ed51f463e8918900121044a3054518ec2180433d53bf80f651428c6c3d500f6158c20747d18fa244d2456c7692321216e32b807d27851f46040807d290a4622327c7150cf105f60be918722ba1f44a36417da3120204327807102f9193e32788ac8fa3020400484112312195ca2b464f8102002420891890cae01f48ae867b0c5a463ca5291890012104404086570c9d05f68ae8657001210449df817c87e71bfc33c4081810201548bc83cd23120fcc7b5806d00de01ac881913521120784328885b0ca619548c69191051a15241a187d090b700248c483f31ed6216c8bc803122de10548c5c19f230d22fe46687eb01c5216e04083f31ed601bc89a806d2206457419d885b22f202041f98f6b00de44d432881e100d6422402a80090822462433e86d70dfe1c2c8c6918b051a1a0c45f820687e702040049179083245bc8c484110c5e007400683f29167237445947d18fa2081a41dc6ff099d0f8e23885ae810345e41e6800923120f8c41d9187084610540408f6b22de44d401880690ca219540c981992322440c866853f028e0d0c0bd87fd117a218c200483ba91620eaa4cc0e10fd3236c3f4548ba3120024208949c9177233445d483b833e20eaa44c2550c4a1224041483ba29646247b5883b0cb2087489a483b90763daa1f1c00908224624a4e83e2917f1b1440a8845117d51e631794889d1b0f4c02583f290774624004841922de18bc41d43e387c63a32a32c195220502060049189084610547b5808122dd20ee208867a894f23bc41d837687c752348c4417da322515c1f14009a31200242538077211201c47b5807b220601f489a865728ca461c10e914b295e042c0be54658892518610e949d22951c9632b9498894f002402a918922f2129c392806d00de440c89a865128ed4cee0a3852700760582392d1890e4a00228c9c3a5066d1f7e08580868e4b45e47b584a700aa1c940398197030e063c8449187219a042c01780870fbe2114433947b0ebe4642392d17928ca44d432881e11ed6129c1e6805522061c948c3854107fe219444e881328c2040408f914b267646441a1820723260a0438a82eea8c33dac8bc8651230e51e41a1821d2322452c99dc655295a52ea392d103079a522c0ce90cd028e08748a5872523221524a2f834328c11c960ce90cd028e19440f083cd0e4a14e40bc47258caa0a743b0918f0c0219ec33b84550e1645bc8c5852b0c4e1c9499d83e4a8cb006c03c80750cb2082c1df81c4a71300bca328086894f129c037913522ba5284037846127115286a509186a94f0c4429581608beb17d4a0254658fbe211443383fb879a0fea253c4a700f222b689a915d04423daa253cf6b094e22b2a13c549067e5192456c1a900aa45747b58221226a01d484486590036522c04387d911b61fa410587f78502038a253d15d094e088489a44a780ea129a0bec62f0c5a45bc456918e801346240048f6b0fee04040be8657089a529ca2b8093231e064c0cf8199008a00fc8819187219a45bc809942729574e740af464fa8ae193a3fbc0091ed646243fb817ca92f079c9c947f78cae0f54226840f0fee51442b19497230d1fde32b83d5089a103c29c9103294e515ca35867b0c3645bc1e5918f033e06648c390cd0a4a051c01d8b4f07ca214c42c88db117a1fe43fb945902be42240949012a94f457432b844d0cf618b48c7864f294b1ddc8c3464fa31e45749df864ea84f00ac022946f22dd) (q (ReplayFast.packedGroup 6 0x54aa3bc03f012551ce03780929ff33fe48b09131043e4512a34c52b1b4d514e0378bb4a86f121401c942709d6501e43f8856902320440e35189a31240529fcc63521114346022807121a14ece9fc9436a02f1c5433e500f80e2463a7fac62f063911ce239809e8beb17d49eb4811a02e01b4807918f1022010401f8ff50009405e036900f231e20440228005032a405a9b7d13322b6086c8a450cfa766456a807d36f000a2044022803f201e01047fac195011a3fd45a8884111c606ec5a98adb169e15c480a81b3219d4dbe036943f266a00144088045007e403c0ca808d2016431c7fa9452a01f01b4807936f266a402e0c981952016457a9b7d40722fa10a48b6500f8866109c8b94811902201b4002900f231e024c0ca81010326238c8af915b0bbe106c6dd853f22d2404c9b79130a8bb51748ae546190fe13c2a1fc65d081d403e0ca900ea1a3103c2fe831ca01f20440368005287e434480780930202064c841915f22c2456c8a280630bbe517e32186eb280a51769f984f0a8a7177c5a9500fa87e238c00290d11082204403680930266064c0c6900f22be43240dd81b30bbe2faaa1fc811115a064c8af9437a2d21db48b05427890a4f3aa03c41d082645ca9fec63507e14fe63b8877923494f1e37586e9233d4f162d484caa6b74d6c8a653b3a29208d48be538185ca19e29aec0b100514d0e2e581ba9feb044408d8ff4a1a34d0c8bd841d232920460368093032a040440890d1266a133c32f93c2a6b714fc8aa50d1800a4344471935b26ba177c7fc9381225e0f146ba53938df619f29c0c21b22924dbe8ae886110fe13c436b867ca6b74d6c9aed137043645329adc41b2292086c89950d1a31e3fe67fc8223046a44ba863c7fd0bd93fe68a7821b227120460368811266a36a62678bb5854223be32f93a4902301b40498133031a06541a780051022133c4718841037623bc1f9862f0c5618b425a8335202e36a42ef90cf202a466c0d98311176936a65f58da91a0a36cc0ad8ff9090a432a80bd01722f6104c8b85017884e106c8b648ef91de402e89b8223232923be2ef934317d623bc11190d10366405a477d0c70366402a408c10107ee103c8c7863f0cba20443bc8223226d20468469139202e23bc8d08061012e0a344088206a69b1dbc8aa400ba736002a9a5c62b0ce94d0e219841b22f94cd6332840ea32304440929080a31f195c20748efa27245f419e88ad2349238e42085ec91bb4d94a5248db8cc61d720bcc06702f123563c29342919b0e84a1f40d98d0a0362463c78d266922f61d0935c841b0f4c10643f38ca60fca458c6dd291122be1e99468914f0f34a2f48a58ece4ff2152c703054912563c284948f331e143cc41b5835a06d21efc3cb07bd0f861e583e087cf0f2c1f3489d86a24d32103c1e1040d0ffe1e683fe8f631e1c3d847b78f0e1eda3d9c7870f651ebe3c387ae91371e149ad48998f0a4e023cac7850f2910061e684008f2f1e143cb47b58f0e1ed2428c42d28ed202642888088fe321443f8483f914e20fa43bc8a71149211645388768fa721143e94865913a219243ac8c710e9206e463881a90db2354436483391aa20ca40cc8d5103120f6471883c8f9f238c3e7487391c621ca44ac8ef112920de4778836901b22f4406487f919a21fa3f1c8dd0fc51f1e46d87c68bf722c42fd4897915e17ea2d0c8990b41225644a85a0907f226c2d0483d912e16821bbc83f06ed1f3e41e837680171f3c00547c78f8e002a3e9c7d3001546363cd863328e517de03185f6a31701eca29518787aa517248ec423123908460f38210a2f30794a1b516f83ce4fe22abc3d90aad457603494068f571e243d550a987a642a28a5c3d3278d44d603c93c2a20719649e247318f161cc2105c1e7041508060f2820083ff07940ff41fb83ca07ea0fec1e503f908260f3820887df0f4c1f743f587a60fd2344c78d0d111ea63c487a88f4f1e243d347a58f121e92207c3d5081d0bfe0f582fe8a470f6429141f983ca07e23d6c7890f5943361d1934a87e30f4c1f8501380f24e9a456c6612319215603c948c8ff301d4a4d47df80fa4e7a3e8c3d32765158e2e6936e86fb018c034907e841b12841f8417d8052182c106400982fe00a2002c00922f21f44034913502fa00140c9942722b90026002817d28c205f4004876d0ee646448c78563277105f63fc915d000a440c00487df00ce05f48bc427f80de079c14f820c84f309e41be827e8ffb169426647df8fa200143fc915d001205f63ef817d230d1fe6002918b0fbf00143ef87eb29091f7e88191350fbe002403287d1000a1ff4220916f082251fc8c38199219a051ca3b885311b61fe4201885500ca05da42ad47f230e01943e8834323221984004829d0ee6463a3fec0090ffa087c8a547fda8fe461c0028199219a215403287d100e21ff4456809290ab0014022803f290645bca5590128ffb051c03287d128fa001403894590ff61ff446e88bd10aa1fb49c99483800a0024015804522de519e2169466a727024c0808133272551fe0cf80048fbf00248ae947f0fbd51f61ea947d000951fe881913522ba002403287d1000a05f6a32817ca8fb14e42a1945d232151de01d9466a8cb112c1ea855928b951860ca9186a84f00243bc9427230d21062d284ca900f201c1bb88a71081) (ReplayFast.packedGroup 6 0xe9c457c5cf037920ee0358219102347cc3fbc29f04111fb625083ee8eab12f49714681a1e61de40cc92888a77086411184b5a3524a2485e84af8ee64ca2240c4af0b4a12d2154c03b296d05de15488ee81b3051c0bb40959022036404a90870896120484540958a76025400283f7099e514c8c845f580ce51b229dc81101b217d4340908b08c2067c84690830a76133a340c0d90d0241f440880910bea421c002856f0bbe1504865468181b2204404885f5210e025400281952026422c41d90948beb0254037866510224e9404880d9089a4234225908b000a17d483e875528a61b3c84086eb0d022dca3aac0052116177c8638b710d03150c9d390948beb064c851453d850245ba274c039090a077a1fdc82306ed077e276887d10f64e549ea85f481c716a426640d9812a1fac2748063000a204420880d908c221540718861280a0fec3aa91090a824672071c06f0cb24e941408111117d036606c819f000a04442748063012a2044208908503be46548a68643280a2184a2a80e305020a248b7919883bf42140028111012a1fac274806307ee204420885df0a7a469429f80912195036604a806f291a13a404a806f1022077c842868122c2453c06c93a723490366408845722e6001408884e900c61044326876b280a468c8d3886110fe1fb406c93c7233e120c27647ed9ce613a2340d0851022025403784e903be115c002811100c60fdc2088643280a218443f87ed0d021bac11a84ed22d245648b584830ece458c8b380d9099d1fb60318643280a2184a2a81110cc61fdc9d24681a69a45120efc0050222104445786812766177c3319013274a0a043f69161229e0f140ef48af856a2ed4457915f232a41fc3b785f7233a2184331901328aa41ea457d3b30cc6404c9d282810fda46848838649000d1fb63218779000e43fa340c063000a0fdc0f3841108c6457c8ca914d0ede1dd432186eb233a466ca028663115e52ac4308681233222ec3f6453da8be14f23f6c2890d89077e8838e7103be20343f6508589d20fdc04a8da980de36a283fd14d176a466283dd3a5220a0a047384e7387ee133a449c6070d6120ee29f85df219513a6408883b1ce645b444983db0cd213a4231819f0cd20ad48674e73812a39cc274917d2017196403793c29ce70254274876d0fd6460a738c05f01c5224e449917d08c245ea449c44b089a465241dc09500de13a46d491488a7b1db43f5915489d30254037837d8cca4f0a04ac005012a46441be907f10220254274908b2102118429e44e9800a2044208837d20fe0254840883b210e13a42ef945c89d31bac37486e3211a423c274909090774204226853d843e4232278c5df09e10df64088091000a04441be900b08c2113489b91330bbe432c2a0853f21f645040c991310eee52c489f44e98ca618ac379867686fb526c00280950222204404884111ff21184226845926de45741be886110fe13a42ef914d0436457a274c00527e6432c27884830dae13a410d86e322c6459431593de89d34d6ca54915086fb451c10d9158812b025483f881106fa422c23084e9211914ee3b78775212a52ac84944e9833e088c841437d812a41fc40880050bbe1204843837d0a76420c3288411011e064c0cc907d20f615041ff886110c621fc1bd8893010216141a185270a524254842909308b218e414e908d07ea196c23c90910dbe13a229dc7790eee1dc48469093212a525484b448190221134846876d0ee642549dc9092812b0014408900b08c2025489b85df0222113489980912196150429f90fb2282064c32a91310eee44fc9dd9142847f15e42bf8b66812b2044208800522b64574430945510be4e54030900b08b21184048808f047e45c4088918901c6037c146809500064664a5686ff27be186c9eb423f90220244208800522b64574431837b2016116422684610cd201fc41d819303324324088834f056a00142ef800527e6120423d823f102e432c2a0853d0a7639c47398894a197238c5b850c9a202432c2a0814728b120ee8ad900b038e2044208844d000a4574430887f012220ec22c917708c20634002811122ba217c9ca9181290243248b48527007619541f2861b0ced520600285df06b6238c59a51818ee21da48b384cf0c5a4f7a8bbd1590222177c3bb877109e245d48bb86d72901456e8058811089a11848bd918122b6526e0c981c6a3031ddc3b89181230652548c253cf89064f3a805d00b038d5186a0384eca0175184805516da936112c8b6549ba2f611048b85461838e2044a4d94af07b610440028193031a04442ef94610ade118c9d9866122c21ddc14e91a2a8c31de486488510cda518442b549ba936071aa5ec14702f1526e00288110822064c08885df293644e43bc9130a9374ecc03183f729364574430886710fe2054278866d22c21ddc1ad91a3040e52ac14691a0a95f20440e394bd088245cc3b68773295d52f68be87790326456a9f9d15d27e613aaa5dc6ff27bd52de29383e0a71300ec0888097090a4e22a54c655295152ce3978f6aa2db115c8b654b1a956133aa57d177277245d2a56c4790906034c1379196a84f00e4a1354ab8e523daaa52c62707c95286022949d8c5e0fc2a4dc6450ca245f2a44c6550cf552160e283bf04114426882853f2211520e266847128ff0274068547d85f6)))) (q (q (ReplayFast.packedGroup 6 0x2b411a9248815718ec0ff4007800e02aa0ebc3a526e1001e0038681235218c422686570cf50606062848081bb06040a94007815603749718681235212d49888007082a106c95e930109f61f42003c6812352402c8f980430c6207fc25a80ad2492001c861812903ae086c94441d7a0e6075c1d280dd25c61a048d49311064e064c87981b9225615ac0d9854117d1001e971900b23e6194425a8101262202b49248285000e086c430912a895f18c40fe41d78d0246a4021931103fa18c431d84af2635037604884b481574c6c34091a926221dcc9948779217a4a2201bc09704a200dc02f81b301561f843f387e9101a037415f81d68d0302b4924821323e601bc115868089e304a40e344b589e212d245fc52707c913c603680ad2492064c9448235043613c2430c193251114ee036809284e309c40fc44b5896a0aa489544b58a7641cc01f912b262202b4924806b0126104425a91f310c24b8c2a0865104364a240cc94bd21e521860569249089a087c98d4755a92e4b8a25ac06b262212d4340d48d263514ee9888179218614ec03580a1015a4924049804500864af48d4827904a21d5408c8af28a7705e4861806b014202b4924853b0d024b8c220844d088e4af498d930109021bac2428b610e3a087c0bb91f28d034c44895853b07ee15042b58681096a4c6a340c0a108b2117c95e9301090212145ae44b5815a492411a822b096914ee0568119249113c698d83f3a91a47ca0ecc63d03fd05e606d81c682c70e0c13d40ad815a47cc037816303b204e43fa92bd07e64c44216841526364f049714163815a47cca29932500de058c861817925c6018c2fb885f10c24e54a2a887f0a7641cc04b8681260204240708281277a4e9498d85fd0dbe509c27692bd08f201141f8845709e24c42340c0ad23e601bc0b1868126220654a424681815a47cc03781390fea4af434090f30a7641cc01a81632186514c992817925c617dc42f93950a4e519c1f2931b0c36196422f87170cf11fd60228453012514ee0b190c3015a47cca29932502f24b8c2fb885f272a01bc34090f3007e04cc04981d908be1174229931b2622214495e44f1822213c20ecc17902c602b46d491f282f302b406cd49723e502b634090f302c6430c06c83f3262205e4080813902664c0483981b30bbe00d429d92e30fea02b43f3880d03b102b634090f302f204cc839803502c6430c04b81b302724c040809389015a4af423c883b808a0fba29dc09700c2457442f886128ba1f8ca2a86d701560384126828105d505e61f9931101b21a04879853b263605e403688ef257a00ec293883b08be113498092e322ba217c9ca83e507c2186c3148485235241cc021886784d207f241dc17900da024c0c98043251208548d441798a764c6c06c868121e644ac0bc92e300e211344778093257a00ac021803f235241cc3148e73107505e634090f307e64c440a380d90ca215040bc453b87e614ec9884811833e4a223e5c04303f10fce0b18195038d036606c88672351036634090f3117e4af401d83cb08220fcc98081391022067c9448163218601840f0804301260654038912b25c6051c19d841701b24c6c3fd86310f9607f404b826920e522fe4088867235218f49f148679022067c41dc215251120461f993010272104498888112636108421692e3257a01c4022809290234c441f99301027210440b190c300c2078434090f30e2e204495e84150a4e4b8c0388657012619e4021803f0c5a46a483993290626025c41d912b03260cd40828b1e907700ec1e5814700164cea408c3f326021c5c09c841102c6430c03081e10d0243cc022862f11de083433c807100da41cc31f92e32256025c01a83cd028e15043e9886708010fce208816309a620449888433084e4c6c95e862f29420fcc13648118822204498d90172659204621492bd28c64ca40cf877525111a06340818d22551fd698084110882113495e943726351a060b182a982ea071a0b1c06b025a058c95e804511de024c98d845726221a04035812d02c64af4477931b107641cc022809308824b8c229930108ae4c44154912b0ad615040aa811b0bbe06cc5b8934315c10aa60aa806b025a058c95e88ef263620ec83980450126114c98084572622064c94490130236177c0d991a90c7a07f413381b9283a2b8a0b1ce7108220aa4944881123e606640cf819321e64c4489587f510be058c42c939b02be41cc41d931b089a4b8c32885f482c70aa4944819921e6067c9888527007639c4208885107ca4c6c314816323511fd61549289032644ac0cf9311033243cc7388411272a1fd445f815f20e5204603587f6855301ac80991a902c64c6c111881082c704b40218e7108220f6c230844d08be18c498892e3260207f40ff8269060241cc240848502c643cc0c6912b0ad6046c2a08b5c82c700e429382a902c62162738c12d00d6024c0158043008200fc8d490f320e618a47388e732512404e117821526361fe48f94e73833e064c988912b0a4e057c9ce83e49ce301ac0968093008646a4738931b0ff247cc10a9289033e4c443aac427082a1d52738c22f085a4a240cf93108eab1d549804163a73606cc0b148ef808a116404948bf8076149c1f083e508f218a4a2d8269235120ee04c803f025a20ec8d482690e9a034c06788bb82da) (q (ReplayFast.packedGroup 6 0x5172a36c5070281519e28386cf01e61332a2fc51b0aea153aa2ec25d06ea0c62a2ac7b9289550de442853081d311dc07446a18d4e1a8430c541d876e466e2eb919aa7e70edc3d950f38a0617ca461c0f30555166687d86ed0b3243cc46153f18bc24f6643b88d6a78f1afc46a53c1834a00fc29d53bb8baa420a9dcc12d013d23b628d85750ea214c447687b2a2570eb489553b38a1a508a9bbc0bd26ed4e7e1ae82d9078d4e2635f87b4a6ef02cc01440e981d2027a9b7c47b0a594d6e31a831c907f20fc474534d906e1d5c44e4887a6d61e523ebc7d7110d4d2617a932d8e7a4622994c3c726a61e5a807d00f09154c963368780888b172c222531b82ea068a222d337037a011c05b8444a62306742f75189873a4622980cf89046e46ea895c5c922554b8e32f820aa57b1fbc42f52898ea61ecc846877ca493140c2f65199875646628f9d33f0f6946a636782aca347085c8dc519f9012221a8cec783078e236642788d8a2571ee4895519b8ea21eca8ccc5cb1fd1464646f8898a3130c6441988e50f29460e0609382a3031cec3bf5177840a0d1a8b6c2f50ea608141a3883911e6420a8b4c5050be545963a98d3ca2bf14142f8515b8b1217ba8acc56f0efd36de39d8db6a2a316242f651478d7e43ea899c4df11a90a0e1418346a2571aac9cb510991d2441e43b85e0a20b420c39b88f111c24f62880c6ad018a09ea87fc5bd113143ee9bb87b4a1e721cc24850cfa876096a83dc3bf20f5432e06a8748a19323c44708898a1870cdc851c38704ed425e1c18276a12b16f439b8794a1271cdc8665091a0261eda847c77f211b1f54479508b907e23da843c8850a5942163ac87b2a1070eec3a987b2a1030bd4253507f873216ec054907d82b606d283dc0ef039541ce9ba87b2a027223c47b500f908a23a27f4c0c1037d3ce60d990de9ce701340fc4e718c6207ea6d4c5cb037d23be318804303f9222e226900e836f011c0b981b70b5d0526039814885ff052c17f48618dfa19e2408c52b2949083631e844f041905de03a8176901b183c3a447e3894e207412e47e18c7a01440fe402d809207f2003c0071fd21f848f9802d044a4c6a016c7e123e6001c7f4802d042e46a2016c02d0c621f8ca5d92488fc71f848f98007043a3fa21bec04d06f91f86406931b0fc6001c7f487e1249200b440882292351216e00681fe8e5b1cb417f48118c624f7a406c0071fd21f8411b92488fef222c2a547ed80960fba3f3c63d00a20fd23f1c7e1249200b43f1931b0df64cb23f1c007046e3fa23f0c02d0cbe0a8410547dd8b5e053429145ff8c1e17fc3a446818c7a1a023edc04d065a02aa3ecc32903fd1a0622786808eab18f4340c051063919262aa85ae8bef012c3f644b5809e4d22106c04b04190a66317829888a3130c2d7444582ca00a21f9c87f0fb90df6318817b864e07fa06cc62927ad016e38b867c805f18bc22a867a805b4c940038fe9005a0034017931b01b2016c83980492352085c1f941238cb202b6318867a80b700bc98d800d000e3fa402d9249043a0fca02dc02f263600ac00680071fd2048c8f982172352014495e837d024647cc318817b25c6192c0038fe900b602b221fc45b0cf90df600381151fd105ee0038fe902f6045c0819301097a430a0bdc0071fd2016c0bd808684cf195c224867a82f7195c3ec87dd0fd221fc0bd90c3097a4c0424284ed0dae19da0bdc0071fd2016c04b828d01c1048e0038fe90ff24ef4861828100ae025c081808729321f62017c00d000e3fa41128237046247cc92491a900a2012495e9073086200bc97181230fee430a017c0071fd208941be91f2805b4c940038fe9005e41cc01680d926360894212875523e5036606c91a90c6210440038fe902f6492410e91f30cb219ea0bdc411000e3fa433e817b0e2e4b8c20f930081b3001c7f48231042e08a498d91f32492196406c92e302f7001c7f4946b27824af4215930081b3001c7f4841f08324c0495e871708a100b60038fe9005a12d497182672186015c08180870fb61f643f187e902f64c6c11280d882f7001c7f48103012e015c21f91a9042e47cc03e817b277910fe32b80071fd200b431881fd049a02bc23c8299257a121498084450cf21c5c924821d10b647ca14cc43f07e1099e0038fe9005a17dc98d829904ce492498087f9022e47cc10b805b044246a404392890c621f6c0ff939506524ca432b867b28d6112495e946f262117de03b80071fd2089411b91f324920a7c9cf44b5800e3fa413893010246430c133931b044a08dc8f9924900ea1fda133c0071fd23ce414c924902621fe48f98217044246a4944863103fe07f4133825f06360e3415193ae8533001c7f4821d23e60a1603a948c824700b4081812284e3192402e802d022e02b605694048247015c142402f800e3fa401791a9042e47cc114924904624c6c42a87f9038d00be0038fe904e24a2401791f3044a08740914271800e3fa411982390247492498d8269095d00be99280071fd23ce40919249046e00bc98d93010c62196433b84ff0cf5048e138826903fa1d342fe831b0532082a017c0071fd2048c11b931b0c6252340ff805500fa01d419392e3218643cc20f802f050b17dc056d3f1010d001e00380ad102109c61928270815b0a1405692492016086c8f94285a636) (ReplayFast.packedGroup 6 0x53a6a748846abe31d0c1995391a7221a6aaf7c16902e200a2af6c63b0e8557aeac58dceabd30b1416e8cd6abcf08141ab91b0abcb059c014554187ae5502398c2fd0e61578e1988333009a07f2af0c9a713561862aefc69118b957762e085c517ed576e23a8688abb30bec01455d7aace0cdaaeac733066d574e2d484c8aba3012c23655c5837a57140df55cf858a0b4461055cd809212baae5c3b52b815726470958aab8f01d49e155c5808e034aae1c1bf037a011ca1555c18766325aadfc2fd071956f630085fd0ec156ee17e8336ab3b567419b55b9871a4dcc1238618893b0f5c24e55a9874a56a2adbc72f0c3156d60378208a077042481d55b386ea0a42ad8c175069156be42495ab91c256aaad6c2dd05a231caad5c397212a37b2ad4c2772b4f0c6c1c655a589ea4222433c04910cd568e34784df2682532aad0c5a90955532e34794caab3f1f840fe804308d956761c3827cab131a44925557d8d8e1b2c30c555f874e06f2a5fc3a505c607d4366c24304ed1b2636486cd0c314a261de94be8b2b0eec94444e9882613a2159c595056544162ea9104aa3f18e4a8f5389877a4e229fcc47127f14d7e2e9935e95fb0b1457e405d80ba557aa91c5cd2a450b3e1b082cea2030b9c8804271883e09c245fc03b117d42161dd9084a91f171cac4535580e255f206cc03d01b107ee31d81faa51710bca474811807620427f4c3ab1fd1229e03388a6a4fb0e5c9aa44a5a5161d9c3b7876d24f90c8e31b84a482970c8c0a5557b8c7255eaa87c5d12a1d528622c94a0a66b01f499a517980a245e2acdc1bf2a76034a842c5d72109566623884f70999547e1f685cf2a3d565e1df80ff0399157e330855f081d4fe69fc84ac888b0eac2225595818253421a0c5c709ee17aa01ad33f0f6a1ec42cd8341094d002e04b80350015564e078813cab230b1c9ee558f81e2072a9afc57126bd43ee1db86bf058e43eaac6c3a521460cc2ac5c3972129562623884f70961561e5eb80a51add56162e781beab071abc3d5558189f24222abfc57f1ae11296024827304010d3624c84a50b5d0d2e1a6836f0695084610881c88297052c396557d888e51daabdc04f07e955e62ac875ea8e318cca3855778bd21eeaabac4f50e8d55ce06286b0a8130074a04518d8e0e4632254c635009612a41fa55718c424f5aab3c0492acd55be315949eaadb13d433e54cd80a25332ab5c63507d955a638586592695559e31b827303f9559602194ccaac704b426655618e1618ac35a54cd84d653323ecc63b0fb1555631c9554aabf1064a02555d8e2e10faa3bc13528ed556e06d84caa80f501c9eb555984320012aabc5c507461e5aaa3c8231099002e005816088a718d402284532a8d2d36a309426893b0f5426443f3969a2b6c0548af2810f18ac379849c80b3016427683f3010d555622783ecaaa7554c57e8af1057a2d1a57ec2b9058e2bf2aa9caeb16260b4c58355518c561ad43038674aa9f196433b459d809a1672aa6c9330ae224b224fc635093d552e0548aea893f127c1f655498c6a113caa3c49f07e15516384867490cb181c35c48138c561c2422d86748803204c4328400806f046401b5543916e4ec49eb417d83ce05f2aa0c3d509a107ee19481faaa7f1a7c3528618aa7b07a40f382aaaa774e0c02394eeaa7306240c58028aa6f17543c381ad0b7220f22cec32d0b3954d612482b0aa670f4c1eb84aaaa631a8c34e8618aa5f1cfc3a08618aa5b174c2ea8d98aa5718242fe8748a8274e0c2e883af037a011c1fa94130d461eb2a94c185038d549e0c281c8aa4b0ebc0de9383008e05945158a2f1afa02e401455238d5212caa90c4710956547e31c84b5063a03240e0551d8b5215a2a8dc20f09a1546627c826caa2f257c0e88916aa2b4a847e784192591528e37b94a2aa2710ac2148fe488174aa47de8437257503b6076840b099d20fe3c2883eaa231924265550f875e1ea2a46c5d12919543642483c6a9df1744a77550b87260ae4a8554f389f64f322cec63b040111ee2e894f28567167423d852e855f0acc1c182aea9a30e9ca6844958b6a442424a550b84820972a84c6a90955541e2c48338aa0b140c3de550381aa148a41fc83f0f2d540635d9252a9ff1624a6454fd830e06a2a7dc7b3211a46061af9180a9f31d44a2f54f78b964d42a7ac8f30f6553ce0b694eea9e3030c9c154ef875e06f2a76c3af2706128c3d554558b925152167c73907421a443c988e511ce20cc41182cea9d7030c0dd54e990520a3aa73c6630415539605081b89b6f1ce46db54e384820aec46654e18a3e054aa6fc1a529bb010404954db89ee17b2a6cc0750411535e15e82410d2602a412e54d58b92457aa69d497099d50dea1b88e4a9a305b40dc54cf89b643eaa66c63703f92036319880d0d6951d63049474a99717043cb54c98b960ce2a63c2410fc553163c3875305ea50643d954c38d2636baa60c72f0a4552fe15e9146a97b234c86654bb8efe42343d954b7894e207412d54b18b96457aa57c079041152b641594ab840a0a3aa54c5cb28950b3e16781ef04b60dd418b54a58d7e1ec2a4dc5b30afe1782a4cc63b0c6e1eb2a4ac241057a0972a46c3af272d52162e08494892f1a8c24b90caa90311c4255545d8726517442483c706e20dbc12e831910662082a2ec81f1062))) (q (ReplayFast.packedGroup 6 0x233445d8ddaae273e848468780a78f325c9e38d4aae234e84642516d8d7e1e1c3488241006a2074460949502361bb23e9c353077a45b2182c1ad0fa60c140da4371a742336a187c3bb0da5093e1cc824f061e0c0c1b8570f87220c62b86c17511395c2e348927c837703240dd5709aa7603dab83cc8506a2325ab6ed6dd1a415c1635f924f288e4dfc92597070d225c1461757078f0e359463a824100695c1634890ff18c958ae99f87872c565882b81c3970f2d5c069c1953b2b3650aca9a56e3873a166e99f96e30b36420a897d42f225e00a29e8c66127a15b9628d83dd0a591f3e12083990f9d0c2e40f87cf0616096a9bfd37f0d0a5b92af1cc491b3a366c6cf8ca705da578ab5ad5df1bba31d43498e00abbf5ad434795dead6b5ad46395583875a560ab7fc3ad07195bf625f9088adf70a0c25356f98c721d22b7bc6370d615bd63ab85750efd5bce1dc9080ade31cec6f756ef8e6e344ab76d5270ebd54f61df80ff2a79597e3a9965eadd7007c00880d08da7175c36956e385ea5b8ab74d5e90592366ab1ed6a318262ea4607966d059258f2b73c03f01a15b962fe86d4adc71e1c3a99620ac7b493cb1e9254adc34cfc8cd56df87660edc6b3552387a60f5cb5f9522adbb0d446b156db91e2466ab6cc15b0e760c62b47c6570c3146062e686a908e25a3a1fdc57523010c16186830507f609623e9c3990fa55b5e394952b0eb9505e8cd8df686130c2412c4843987a0d4462447d38ffe2014253882306ea0c0c12c415987761d64a0b908482af055c0ac87d286e3210c4758792852f18dc02181fe85270a5c1b88292adab4db4b69d37523354cb62e2815b2659076602881d8ada318b43a256cfad9e33ac1ae8d32ad9f0d4c1ab8cfaa78f137c9e356cd8042004c06856cb8092011c19756c9ad8e597c6b356c78ea61d5c6fd56c58ea6423ab61c017001a034ab60c75f251d5afe0118015019d4e362e684712b4a0c749c656bd807e51cab5dd6ab2d73010c19756b784463e32b5ac6971bb511ce12480b908e55ace318862d0669562635b95891bb556b6ad68c4905aa366aa69d4d3055d5ac63e0920cad5f07a40f382ac917b0e8416a8691117a50eea1d8792ad5b48148a2825720555aae197967f03f91ede31b86b28da71d643db46d18da21b4c30c56a9ab2e0aaeb3b807905555a96b5296a7a0821dd483756a58ed61d9c81e55bf8f1656fab51cbcf0ea6304ab3bd67705615a862e686a92b015a7e39a87c8ad3b1ca433f8742ad37404c2a55699814e1a4cb4bc5bb0b315a5653a8a79005100b6b3f802d065d59fe197863b0665578e35f95e3285a493aa9fc47109f21334363953eabc71a4435f924b26fe493a3ccc3a104ba50ec3cc55cfab9e5a54653482588e259fa3f1c3310c6e578a2cfc3a12129124612e87e3104a167c4228490ad271734b495695858a0aec62456938d521eb201ac3bd105200d2b10c3b9267e20dcb1084a6ad23090412c568fa11212acb46c04b28655a2e24180d8ad130ef435f8294ad0f19ac378568587720ef46b3509b840a426ab41c22f23715a06319862d0e353d8e7bc8f63045e3e0aa9fc4f9099a1b2c30c953f2cff18e425555b1ab6207222ccc4df05920ef435f8598a3470e94a77832b2cf1453e2e894ef06561eb2897c183038d3d967b2914f23463e627b2cf65044a08c4897567da49e59ee97191beacf317449c1826f0f5959de36993c3055559d61c3832104ed59ce16b82c1194d59c613981c0ab531e24ad44fa18772529218dcfa1237e085c8ab4265874a0c6c1324f659eca08647bb566f874a07ccb1d52078cbe1b527cdc20b25c656d432c8f9b240e08e4920566d981e1afc5d4566b816e027ab34c233046e08748e24f7b84363deab33d42f038d599620284ceacc71a84aed8618acc3169caaf565f8ea2356ab2ec4171f7d596e16082051eed0996132838cacb30e940b880c70371595e46f933f21095956b298e17046a3882b29ce151d6e08e47605651840a0d6c8d8564f88061322b26c743066d58c6b188f8cac971af499f87b0ac933b94799822f1d35591e4789084ac8b117c33e56438a4616bab20c3bd233558fe8e68f8d045a450ab0ec1c92c3a072ab1ec65b28ea1d72b1dc03f04e9426e1ad909aac7340cc7cb8103213958de7d095b5237d58d62eb9388a97f0b8c12193a2a6af0efc9ab46a78d4e52fa9d1c3bf274558ce9719632aa3701e4a8d53c5a78a159ab19c7df29b2133ab18cf7504323f92b07d60f1ac958be1c38336ac5b0e5c3ca562b8b361ecab14c24307521aac17187ad065209dab13c75318794e8e36793a2ac4b0e541c98b92ac470e0417d942f039552963a994a4ac430a2c3d8561f830a0692b0ec17f285d586e345825cac331ab413c56178f5a54bc125c24b2bb55856ae98566ac271e749b2952eac231e6c19947ab8d521eaab07c20519b1583603580730345582e0cb81c8ac0f1b3cb0356098b4616a4259560781fe5462aecc1eb2bb158161ab8a0eac070614acb4035806a0a42004c183001158060358092a85f03eca1755fd906e20a410283572bf914ee0d5853b03490a2e1ba828b068d03e617d935681ef03e407b55ff83e605bc19a509ba13653648d855fda2ee0dd414755fb86b22f3aafcc1f3281d57de3a18330abeb09f43878274abe70e9435381f504f9) (q (ReplayFast.packedGroup 6 0x4cbaa840309860f5427f86d70bb21efc1d497510e3a1aac351879f0d3a1e6c354800f05f65c9c3f183370fce567ca4b819700b25c8e07f966ca60316e42d98ade80b31044b91930100b248acbacc22523694c067cc8f9f0ece3e7202cc059044a46f43b3930080b340d490a9111090a0162ba8c5d90f7e05bcbaa8403080a130c1ea84ff0e0e1124a3596430356068c89a875f01fe070c861966d001e5c8cb909751245240cc2439238ac87173425550c3802607ccad482472a5e430a17dc2fb2c855d5e35186a907e9590e1c482fd2c855d562ec847b0f7d5d4e9dd908d0f055d465b28b2f16ba2c2c3ac820523d15d3e2e784aaaa071efcba685d12a061eb2ba6c7bf285217442d7574bae96241415c8902ae970b441628990ae935b2c06b57478b0635ca05fc0bf0051037617d80dc90cb17f44325745ae8a2cf40e88bd6ae8b07540e98adaab730e94adc57438b0615e42bf8db0abcb011caf25741a58e4bac2128fcca1870e94861573f80825792b9ec16f00a55cee1ca8393072e2e5ab9cc0712e6f010c04955a780865802192c3252b4d458659581d117893dbe0d1832703513d8e7b7973722c208641188f62ae6f3dbc11c82231ec545867b3822522613dbe7b79161042a08b47b15161a38a085c7d34f6fa2c244e41108f6eae6b05bc0b3942eae673db411fd57f03aa08fa7b6d7331eda08641188f809edb3db41129136ae6746547ec821723cd56761d2804b009e56727bbd733236246e411c8f76ae675ccc7cc82231f1d5cce112822124055cc611f81d52e5f15e42bf8d88ae5b46dc7cb821722995cae20786090a455ca6a08827904ee011cb17572789864f42b92c1850b16159a84dcad721362b4ab91c1d103aa3d3426e8bd8ae43177c7a6823eae3f40c42449210ae3b18c4a44571b96160ae457a5719814a2e2a4d8c393072e26c2b36caeb2cd95c262db85b51b095c1611f84032de315fc2c18b4eacdb59b460c82cd160d2bae16b8aeaaddf18242fe8742abef07940f595f6ab0b030cac255f78c2e1814afb56e9a4523e5c2159212adc748e4b6ed03304ae45321a3c3b3068d55fe2c1957ea2ef0ee48bb56b18b6e16d42d98dd2ad47168c0a956978b521342b43c0852cb52bae15f82cb15d559f61c9839715fd57c6b3f95f0acf7174c2a5566d85820adc578563d81e254a2af5c019001a05caaf4c4d72d0d22ae1db88ab2335578e30a86030e910a4615b82410521577e9c49375299556de39987a8ab670bd43e755af8d7656ac92955ad8c761d12ad5d5ab2de2348aad5c7392ddd446e93b911b0a924992ac4c0c728bb05ac0dc4f4da7a63d3408c8f94a82f25ec0e78a36a82b25fc0e78a3aa6c7064c0e4527da6ca56dc2d74ecd898e12fc2314ecb83de45122cecbbd039e33ea251cc11039e36721bbcd9b039e303a1b8c4a315862afc1b8927d2a7653bc9c18377016e0594897437786e249f4a77953b2a1e0ebc3c484a3157e2b0c701810118ee0b540b295891b3e31dc23d8d25073253bca87859d270602840aa948d0d161ccc7018cdb05da5a14120949510460e64a2e8ecd1d96455c1818376a4fb128c421cc13039e367a1b8c4a31c0638146cf81cf05ba304c4218371072e03346ef94cb11d6213c9ee8ab786ae359a421c4a31b3e073c6098e0305ba04049d08e051c0631dc3488d9f19b60bb4b42924b0d6e22ec93e8d248947210c3c494150ba25234a9d94ef27061a2c0b280a10946560c05b8ab727424d9489789c514ea5a5c5464ab7a70602dca7781652a762ad455b912e8947210ca0a938329de05940aa948d0d16543c319873308f654ec2e894170f120404ad6936327420bb4050868b26ca128c92786bf18423214b83945c89471a1435a86d50946183432e942f0e8d4d8e9c180a129de05940aa873308f654ec1d78789156a2adc639936319ae56261df9709029607141c6824900114d8e69083912a1620844198d632dba4d8aa0ad3a1282e073c08082ef2c791b4e1dd87590da650548bb5417a742366c69983bb194e5ba435f94a50ea623cc47a88391056464283ec39b20f94f1e9d08ca6a6ff4e84176507d8b7e41f28c8c20506b656cc8bb48cd841256d403c81a0908704044218e011b3a0b749d08e0119b21afc177960f2cf9210e9d08843119a0d3c0809191039e0edc1cb82dd078e211c424933f11c2532c9bf93c7019a57aa9e3c397069e0edc1e3884911c2532c42382ed278e562462e53c7837622ec0fc970522ae30840f78c84a6ff59b4b5187b0a323210c4668ca70d7e5ba40808ca71a660bbc92782052cf53e6eb719190919b366c1db88cd077e549ca0b95ab11e123361cb83b7069e57a4ad783c690874e8442188cd19b21afc6ce82dd02023594b0782ef1f360d5c8e64843a742210c466937f039e0b741cb810105de5ac4afd80cd06ae4f1a9bfc101194e5ba446686bf1a66329c17782051f3646fa0ddc5cf02d606ea421d3a1108545b64559084908756b446681012bc60bb40e783972d6245b4421924b0d6e4dfc45d924f0d7e5c1a421c6912bbe210c45d8c2ea2db2e4c5e7916d175123366cd81cf181e358c46693a11bda0eac7008ab7156a366caf48cd72e2e34840b694d12cb2588c197826906ae5ac2b8bc39706a243fcb8ad35327b923369d08c732b5a38046cd810105da335cb5882412dba) (ReplayFast.packedGroup 6 0x44d40cb846d0fc2468a344d6130f59099e99993a10056546413384ff0e261764ac687bf0752003caa0966d0d12079c3ef84d10b4a11dc3d6874106560ca41f680530412002400c9666ab1b54a42c74689a7321a22133c5d90f7e0ea4a14802b099a133c38e85a508ea195c3d696130e820ca4a2b81e903ce099c20193a3054659b4b9653338bb20e9c8a787bea3bf007c00880d284c71f9cac6402b80561c0c1319332898b0794ace4263a3be0e9401587030d8e1b2c26286cf0e021bd42ec87bf229e430cb2183a50bb21efc8a795a90706098aad4c3a504ee57e413d4263874a17643df914f28520d3c0e495a926e6584ca0881f304c61a8cb0e818512362424480894912660e5415f88aaa8230e94b9450c3874a0f4c861969306525674a9750c387a60e943f3827728220e0c02790c28497092c3df55b98ba21eb28efd1df00561c0c999c6fb02ee0162125d74d0ba20f6412551df80561c0c26386cf0e021bec37a85d90f7e0ea48a7918102ee468c3f384672e46426a8d1d66d1ec943ae7b283251d823854851c2251d39138e2719652a0c316b42644f81874631327bfd0eb0366417a7bbc205204d3dbe0f281e92be91f8e06881f321465b2a339c431253d138eb2a8233046e3b62130c3d90c2a182c3ae856480b301647bb402b8fc60e9401585d90f7e1aac130847109f21734b49964309621d0474642618fc619cc17187190e2a17643df86ab074a00ac07a849d1ede163c23d952729b20e0c7c095f501a2012c13084092e8a138c0029515043208c47bf44e389c613548304f81893a03ec07a81e503e63e0406e80289edf127407d80f5234653647b793991ed93dbe0f281f300123dba8d1c3a5234659e4a7795ef065a079c7b146738bb21efc23d87e30d560e9401580f50ce6163ca93838304f609dc02480d08ce703fc2ec802b29b21efc23d91df27320e1e3448673070d477e07f85d9005653643df847b0e26452cba2933320c213549cc96e923be08747e655a587b21854305875d0ad9540ea8192ab08324b4aacec1e904ed55fea818fb32a43105c7e05503884a10c494953d3a4023e5c116914ca71b18dc35c40dd8a3e0372538ca7117160b145c24a7185a20aec5cf47e38bb200ac3f187bf09f229c23f1c02b0fc61c6438985d90f7e11ec9c65399aafe5d140ea81d30afa2b7a9c6d723001e5d1407f94d91eca1d549999061271a074c578866f015240d29c6cad315be2b5c10283dd23654cce0ea81d1010a4584b2d8b9e9f4f16d42d98b5a8fc73e9c3f1802b08f65c8c00786a326661c74ba2906101fe1354a6c93992eb23e52999c7072296426e00786a32e8a418426a971f2459418656e81d3167d3e0624e97349e9b574c2b64a8784a609448304a71875217348c096930d5254823eec5d127060264acd469d8c5a18c419846899f2e48dc11291b68ce7087411b91e6870f3e0410f8fd8863f2c0458b82b916950bf62dc85b50b662fca14dc753179900ae17e83a5053613fc015941f0bb21efc35587ad0e820e1c18f8466870f17643df83a50d5613fca0f87ad0e7e1d04a1487150ce219cc1c3831f0d120264a4080d08d130e9413d838326ca56e21c3c3a5283e1eb4339873f0e82557c196827707060e1a339c3a52ce9199e2da85b314e10e1e24e95b8863f47541fa42fd8bb213fc015941f05360c7ca1982fd08ce1efc1d497570f5a56943a083f485fb0a6c18f84ff00561c5438386710ce650cca0f95a507ea11942b786690bb21efc1d487ad0e661cfc17e86a301b603fcb36838721350bf6351834f05fa0e1e24e93330c32074ca8b431f874e0a6c27f802b283e06fc8ea942a854715e42bf8a86853700ac27f82a3074a07cc14d846708d6012c02795f5070e0e0cb05832e85fb2ba4ba98ad6854700ac009800d002a13fc14d8467009e014427f85d90f7e0a8c19a879b1f4e1c72151c5d90f7e0ea4a1484ff283e0bf438782e90f5a0a8c18f42fd8bb21efc1d484ff08d61c743cd833705fa54c42c5875f0cce03fc104429b8bb200ac27f87070ce2507c99987bf04bf004c00a83a9049754bc3d6402b8bb213fc1ea84c3080a100c015870f0e2a1a243df94290752092c07f82e9053610f4b21940f04be09f434e83830391097e2ec87bf07521c3c0f281f504be598c39f87ad0b461d7c398429b89fe00ac38787150d12176420187bf049603fc23685d90f7e0ea4a14870f00ee130c1ea82e9053603d4aec8f4d065e0cc43ce80d50fb93d362ec87bf075250a434e81c903460e0c19597352bea5a4cb66429b84d207d49c687e684970ea420284c307aa13fc0098f4d08da590c13082a305c60a6c125800f2e7a56fc0fb861884c305bc00983a905d207cc02982612bb654bcaff83370702582a7a6c01300a23d347d3c0ff05d13d361d4804b2b3a09f4123952e8d130e9c015870f0806101426183d50bb21f8c2e895030f5a0094a9796170d12091c17447e38bb21efa351cf4d27a6046c0928f48805700acbaa8403098613fc2ec87bf07523e9c38e86ab0d461e7c3cd86a903fa0bec3f183f5066e06742364fa78bb21efca14840309fe1c1c224946b1f4d1a7607a869c9f4f130cb2183a907aa525ca0780ff01ea1a747b794112cda5c84b96469d8012070c9b94059acd2016410f82351ef10166b348f8304363e9a015c16f0056))))) (q (q (q (ReplayFast.packedGroup 6 0x501ab74cc950ea2327250ecefb083238aa506ca1d0ea22832b65d6cb1c3e3bfc20c8eeaad975b2c70c84231dcd5b2e20a842f1c3558b6b658eeb08523c32771d62d1dc61dd47a0562d8ede58b2b65c42d08663ba2b5ec63d27c159e678b876f1da959d677c876f1da158e6772876f1e8d58a6b1c9628ace312ec774566987160e141568ef91d463b4475c8ef1067a1b841438c98accb599420e84291dcd599677e84171dd158a6b148ed6acc757b479756619d823aac1c58385055a3cb41438ec11db20f14646565b8ef23bfab2ac5ed2851594e3b7876d1dad58fe3c6878b03ca0f4c31e861887bf188c292848307bd58e63bc876d1dc558b63b38edeac531dbc79256179e3a114c78654079e023bb420c8e208c3f188430f8ef289e7120c312940709e540561299014ac2701bcb9b54058bc61922000c41309061894a02800127ad4d6662a919926b10a561b58294abdf00cc31283e4abd757acaf78fcaac0b58fc11082151ee9471e8e392d1253a109c96c55f9a47a489c20a921aabdf4a7421792d8abd757ac7ee8419256557ae20a84231f79471e8e392b308264bca8e3c3f70836471aaeed605146d576e0a3800aabb308548df55d384d21f82aa1c2692b99500632894009163122401c9543116156ee937841524c5471e954841525a1458e904852523f944ee47888e12aad3ea6244825718513e16af594dc9ee344ec7b88fa9042a3e1289dd163045a088489d5163a2c6085c8e3559da7620f9aac6d60109a155e627e85ec8f23234cb16436d8afe1cdc2e087850a36174ca4d889f1142220c470852d0f2a1e441b6847f1129550616983c691af0d441e3488f911e235aa1bc35f115550663c3824128324e2242dd0ff0e7a50da2a8c7510aa1082e10582090bfa216a132c5fd278508fe13285a7047d54961d696789f030e547c0552182665af2a7dc5b72bb953162e89524907f0e5c41f48ed8bae23b2a36c3bb2989077e20981dea8230edca7d4325864e598419253d38c0619ea9ccc3bb191946ce115821323c1468e2ad81f4a1870edc1da83b319391a767d984291fb10c8634e867a80570c84078802a86430c8438190c29f030e7c7c050c3a8da00aa84dc47514b615c452a4f7b82de07cc1974a8b802e003406b44758aee15f454543218056141c2ec87bf1ef61c3c38a82e505ce0c842e6958102565462190d63d0bb21efc23d83a901e2563cac981c7099a1ff41c0847508ee4cccba48741032e468cba183a9099e1ff409e87df26663db43a083210652426a85bd08d2de9426e7b196cb03f903760b380dc9ef700ac7abc507104b03c40a047e3840a46f2398c9730e6e2622260c4c1238208747d144c184663dea224cf91236608848fe4387824204447ab42a39faa042c85b426396922cfca428af0849716b426641f580f6103a0d3c6650c31037e02583f08057069c06f85d9005607d4125425f8322071a0fac703074a1bd426286c70d961c04a1487bf0892584c2d185d10b9a2104a0883d503ea55f4abc87308497092c0d3870301be0e9437a84c50d8e1b2c380802b0bb250a43df88250892584c2d185d1108250441ea81f52afa4e64398424b834e1bec38185d901be1bd436586c70e0211b423584c104960e9426294290f7e1124b0985cd04c5092e1d284c50f7e092c86142478c32091cb31423f874a0c9cb3841a78056176412f958d00565464aa080df074a17643df86ab047e0e1c26884cf08ee1c6415181a70fc609e27b7d50306590e1e015823f01be17643df86ab285255041c38f6f0e320b8c26687df1ec6069e0f281f3034d3dbe01580df0bb250a43df8387047e4e8484d43878d560e9438987150cae133426285a508ea112211fc0df0bb21efc355802b074a08fc26884cf0b4a1c64999832904ee0e0c0e5432d9f6654847ec423f84be00ac19687190e264e843ef9529047e0e1a196c0df0bb21efc355942904be00ac26685a90b4a11d4999962906521f7c1968715038e22b4a269732865b1aac1d2871d098a195cb09425f8056546406f85d909fe599426685a50b5a11d423b83a50f7e1aac224825f1ede11ec06842678bfa103a06fc02b0bb2037c196958d0056037c37a95190bb20cb4ab5870d099e1c3c38387bf08f64e8400786a32e0a59b4133432d8dea1c3426684752a32550438396652b3a4f4c23686f50e1a133cabc84cd0b5255043df879b0e6254c40e581e506594f4e31a86b90f364f4aacec70d0dea5994a8c95410e0e1efc3cd93d308da065c0e353d387525d5c3f38013009e56eca985399915a071a06fc0df27420ba2999c3a90f59468e236966504be0fd289ac5d527e51a261c081ca865b0e041bc8330854705b40d541a78752169423b87ad00120cb40d34267801e40cc91b8f97242658e421883f281bf0a8c38984ff04ce00ac2ec958d2eaa4e84b369399246e480411c8f9680af015c06f444987521a22151c2a30d8e1b3c37d826700561124420909b8fbe0162224c5d90f7e0ea4a1493650f5a1d0439f93fb00b10a8e01584cd099e1c742d285ad08ea195c13385d90f7e0ea412f87ad095e1d04b09867b03d2100c22493a3054659b49e94267a7420ba42ec802b0f7e099c36587010df64ccc9d0966d2b3a20940e3909b226a1d548d1482587521b1c36584710b9a5a4cb21882504be0c72aced3a1038e) (ReplayFast.packedGroup 6 0x217c9ca946f117e3cf43ed8e6a815b103402d867d0e2602b432c843f9d6a0874767440d8c621034aa187092ad91036206863107ee16b422f88ef10c2039cad384d081cf0e2c1bf80e6881b18c4baa840d1c4e19f433b845b0caa387c3b48e28881b18c4b9b400b8822103400586c5087e1f44b659355280e1eec50e55438f1a1e2438486b0a80f501c20f84191dd1501e70e84131c314d560058411087e1f4420686c52d96386c773842b1dfa44063dd8f0a887f10443aa86c5081a398421f91008f7717a43dd51018f123c2c38987bc887f1b14730800b081a5b2c880850b087d440600586c51cc21eec50e48618ca6218273cce610b5a169c3db954309651eee3c487ba9cc316b42d384ad2ace12aa3ddc7130f751b16362800b081a501a362c00b081a10443aa97051c36105c70c46458f121eea073c135027209ea030d5d30fa1002e1c2800b00d601b40e6401f841a1f82005c043081a002c30181ff0822024c1e9860b003e04bcbb6401f88220dfc1c486c52cca1914a2b8f011dda104c787400b8822010c049838b0b5a0dfc1c4800b00c2007c880977703b1007e2d6838b0822010c049800b00c2007c206837f07120794362819b033e039c9bb802d03f1039e0218411081a16b41c5809300160184362819f0336065404f812d01ce53649aa8e6108263a94769821b1d7539861bf85a7037a38dc7518eb91cc23b4473c81b3078a0cec5e253559d7a3b5410d8ea680c351dc097809e8017010c2088093081a0e2c1bf8385071216ac0f28029028a5af49aa910128ee04bcbbc83012e7e054c0c996bb2cee09ec466845300163afc76b821b1d51002eab28ea51c7239447738e6303c201841e585270015559620a8ea31d72086c76851018822010c049840d071616b41bf85a70d8a1f843e880c5220212c433e868b2aca585c77e84211e1d585e219841b1e01559677f8f1b083a585a9aac40d082216b42d39565027204cc25887d10d8b1b149aa8eff08263c329aac427082a3bf2362cee71dd2106c775440d88220e2c2d685a7071216ac0f283d5081a5c7c36280432e7201c4bba93552aca04e4099812d0962027c3e880292d7a58b29aac411081a5c7c3629775008601c4b9c83d5071616b41c283890b560794b3a9355097604bc158809f0fbe00a4bbc973f01ba054c8c3819309f6141c3e89668aef30e2c1bf81f903fe18dc13d56bd832a066c0a95675881a5c7c36297752d7a58b40cf94652ce95af6b8f96bd0d895ddea318644aeeb5dc4b5e8eecaedf5dc40f2863d034e5c9e7559721843a3b02ae9c5ad0b4e5334ae984b0ae3f5c7cbb8840d2e423bb2b8fc40d082210e43aa93b98f163bac707971f1df1383e3b787671da255247794e0d8d061b6434d46c5881a5c8470c45fb8ece389a206c3d50f1a1e2c0f285fb0c3210340f2878b0f1a0f542fd86190cba18fc2d385ad27a2069c9dc8429085a10c431083cb0822383470e8e131c52389425e8e0b051a383c0f097270f6e388c34186c511721fbc3938e270446552470b567f9c26383e10f8e149c1b07941ea81a707160e242d580432e7207f470681950336054c014937701d138367868139102b3afc10f8ea88c8b066c0cf83328bf74ee4214842d08620f6c208863b00aa3874b168f15033e055e3ba8ed480ab18ec31b8621079612f40ab805500f601f40388e0f1c26387c7118e271c16191425d8e250d060a340fb97651c5107de0f08727068617ec40a820682af17f425e863b0c6e18841e583db0b5a0dfc2d3840f097659fc021804d009207dc70f8e231c4e382c7128e0d0382382425991a30ab21904341852b0912025c7078e2917e63424535805f0e4e055c2fd567f8bfa103c25e863b0c6e598470f8e270ab21d9c714566187aa0e2c2d6837f03ca5ce49aa8139013e09ec01480dd03f14ee6bb8841107160dfc1c2976f1c425ce49dc86370c763cac7979661097604bc09a81390a0e3cb472a8e3f1d824eac13d82550dba0a2461156619e560f6c2d6837f0b4e0e2478784ab084e120c78d81950336067ca328e7d1cd259fc76c8f31067e0c4467253b9aee25dbc710841100e2010cb9c83d50f1a0e2c2d6878b0b4e0e242d581e5034e4f4430c81fd03fe3aac798865d2ee63c3c2138f1b032a066c0cf8e7d02a63b6419f802926ee4ee4b30577383c20c041e5838b0b5a0e242d5812f026a395471f809f00c200a4b9f814502a639a400581950a4e3c6abb8c1e50c625a3abb7c42b1e1e12f4bb6c38503955dae3808f0aaed300cc9e741a78f1a1e2c1ea81a6aecf1e2c3c495ecaec75d8c75495491d625d943b38eb2aecb1e2cb8f576387aa1e342d685a703ca1db475993d10c761dcc7585761882e2042bafd5491c4d5c7e330971eaebb3bcc3b98eeaaeb73c1cbacc7731dfd5d5e78387671e110836028838b06fe0832aa4c78b0f125522ad6c78b0f123c243b38f072a930ca4ad6420d841a552413d54078822501abaac7131c555a3e3c6878b07aa5a3aba9c04904d250ae095942a8f6f1c443db57518f1a16b42d38ef91dce5d361ea93d0ae871dd478a57378f161e243a157338ede001ab96c7892aee594ab94c48927ad1ede3c687890f6d59c632e963f2ce15c9e3c687890dae1b6471187b784d61edab91c4bb1c495c862088754ae3f15643b25705884a10c477354078eaa)) (q (ReplayFast.packedGroup 6 0xc94ba98e31044a088c7048ef31c690c961c583851c9638b4112822304d2382c727874d02660c940074e4d87ee16b4aad4b4d87ee16b471f8aa9809209a4a1584ca82131b5c9fd861f00ba0fdc00585ad1cce2d3472687231cfa04247958eab0c4a1d8e3b1885e821316b41fb805d27f639f430f8109284e214c9ea800b0f163ad4a00853915523dacb1c4aa980ba0fdc72d8ef31551393636b810900161e2c3818ec31d823934312885f02ee214c74e93d5044a088ca008e151d6e14e485e8f6b27dd2d36733861f0dae04249fd805d1cc2002c08e8b4d01420e2c1bf82b504f61e2c7958e550c4a217c12a817710a6318c75593d5280214e43a88f6b1e61399e9fd86f500ba3984135863727f64cec75a8e67044a5c82733ceb51d9e087c710800b043e086c76c90bd02f63cbc3628e691cce3cc2084c063021213a2a37ce551c9a087c725533b87ee3ba62d68e7c83f309a409981f926a2003a6f4c78d0f125bda30fc05d1cc20fdc3c687891bd23bb43188ee90c3e3bba774cde91dda017477483f70f1a16b499d86d70db61ba47788eb9280f194c36a82a709954cee99d93fb87ee0174830533ba40e1a2c6f48eed0c6201747748e610f1a0e2c3c5837f03ca194c30c801503fa4cec71b827b090e1bfc53f533b9bd23bb431881e50f161e343298619002a07fc0fe81771d460174730838b0b4e219c75c821d1c3204a49a895a8a40f017479fc3f71df316b42654de99bd25db235cc487021213b2135c78d0f1218dc13586b89bd33be475c8237043e3864751806b274e37a277cc05d07ee3cfc76882231df13cfe334805d07ee3bcc70c82251df33a8c0bb90609de7010c035812d1dd7024c76bc19f08c539fe031948a9cfb05dc2654de99c1e3be26dbc65320c12b2e9fd906090bf00e4b94461f8d621bcc83040ad8ee62b2a02ec05d10be3bb4056856f07ee187c234800b0f125d9c7978db70eee14943b48d031db23cc41938eea90bf187c056878b0ee61db4bb38e271e82089446d8eb08c3f5d9c056805d0c3e3bb4797885f0eee3b6242fc5250c4e15bc1fb800b0f1216ac0cc8e69117e21649cd81930ace39f42a0933b0e7237a2322c12f0395187e056800b0c86187c3228ef310be17d473f81930c8a2b2c056485f8016217c9ca88bf1cda0664565c7791dbd19163b980ac840714fc75940ad840619140568acb0eea3b5a565c0ad0c8a080c56585e928512b2e3ba8ee4943b0e1479f8e2a815b02b402e8f311e361e2c1c28a1d0bfa1d6c2ae81c88e0b1c141504a1d815a017479882031e3619143c6878b159601340fe94070cc650249d2920705c62872a03ced91d5608840cd8e2095973b64399878d0f160dfc1c481e5066607fc00a80430c32388433182211d55191602e878b0f121914b3148a78e321032322cacb04061e2c3c495ed1dbe08e411182351c4e3ac43228ec6840702b402e88a72a92080c7978f4126aa3ac4112819f1c4d080e45380ad00ba080c79892bd1c523d1c2068719046e3b2295ec3851e7d080e453805d00164af41018e67033a39a2733ce671dd9080e9aa82031d6a1c6474e8237033e384a9aac78b11b5080e00582030e324d5410f8eb92ec2067472f535590a64f54a5a94008407080c0cf8aa8a57b1e2c3ae88a7081a198c75a88a7001601740ce8eeb114e552420680690016522c79ac85f272a3cd2775ceed1cd2399e408885327aa399c331915d1d55399e3c5875c914f02b4005878b1dd63c94aa48f21114e399c33f817a914f1e2c46d8ea90ec62042056c8a7015a4a2e0cb83e1870a0722056c8a7015a017478d83e11c3e08dc75f87191e4d229e02e88a72ca63c6a565d7671e41229e45380ad00ba481c38c8acaa40f0e142718f3f832a0722565c05d1e65229e56580ad00ba1dbc453862100161c3438c87011db63adc2718edd1162087c22e8e351d4204d4b094acb80ba383c776464588ba04e4b0940ad959602b43224e7b8ece103473d4645870a072c32285e9097e3c7a1f0d0bd07c10a863c682a1240d3cf671187b71c292b2e02e88a71e652aa671582251d69229e3a786c52a9258e2056c0ad0bfa2b2c7358aa9114d3cd67a28efb2ec239ba0bdc04d02f539eeaa48f209cd71d9cb9b8f209597017450e8f1a815b017405688a7143a2aa6aa4874f2e5a58e2453c05d114d28763c495771e65229e20686c59e661d9c7a2440d8f1255da056c74f00ba0fdc2d58f1b0aca02b431d83e18ece3c82056c78d0f16079430c83e11e3a1edc75f86e101590f8636c80ad95961d44554405d815a116c20686310016017450e97371e6a0f847758f210d8a399c1be876b1dad1b16408885327aa229c7358e7a87c328743b4840d143a02b422d874f0c625cdc3b8891d10be4e540058ef31dbe0f841be85271cd90f8601995ef07c21b1423c95429e6b3afc3b48ec69cd7087442a8ea8943b01743c58a1d0caa1d7250ec631081a3b2450e86770e263d1a50ec659043a3aca02ec0ad08b618c43db87170cee1954b9b805d0d8b3cdc78e86238ed2001a02ec0ad08b618c4b9b840d0f6e1c5c9ef86770caa1b1431f954f079a1a0c02e8ef31dd63a8c77c862303c2247439392bc80bb1c5c3c4805d0f7a3c9a02ec6310e2e19dc31f8a1d2516214c9ea805c943b1e243de8f448d8b002c7788f1f1e6a3cfc0198625123a) (q (ReplayFast.packedGroup 6 0xc2698e6100160ad438e8dab08963c6c02a863b1e5e018e2928dd080ab002c00184d31cc236ac15a86bd070a07940d3959f1d564df41438cbe8007000400180630d16015405780e71e02042471040e78c625dc470d845f11de218407382a71e0902be02a800300c6000400580af1dce3c041e586250c62040c1be95491cc63c1c408885302fa3c2c389867682fb18fc32986550cb23c147848ea50d061c9c0f087c88207000476991011dfe040c32a87711e11040e0008ed300c607943c5878d0c62186400a84af004e008ca0480011dce08cc1108ebb1d4a39e43fc886702fa394471c82e10912040c49340af815e000cbb880551e660ff63c481578e321ef2057c05500065dc4760821d015e3aaa02ac00100aa055c77396711de1055e02a800302ae00041fe843f1c363b4c95e965a87fb0ff421fc1092e450ff6aa480011c363c1c95e975882af015433480030002002c03f81571e0a0ff42219549087e3c1c77f84690a4a5dac6da44438002110a21fd76b081a3c2a1fec06300021b5c3738f0b1d761c1475283fd04423b4a1fec0012a921034bad415780aa000c25d9497044a3aba02ac0030cd2055c21f805509c6000c0ab805508ba10fc03184f507fa4e5411c80630c3a002c1c28ed10066217cab88e3508f25d4c0e543fd8c821b6434188b9044a08e41fe8ea089eb385c3ba97671c4d015622e843f00a90ff61fe87de80ab015470a80af21450156aa483d50f1a16b42d381e50bf2187c3b984f527a25d949aa8ea9044a01549dc461f9c4e3d0411293551d6117e6aa486690d8a1db438c8e7a89eb3c944538f4688bb10fc0008e1b0886089475293552b59110e11c8ed2887f00040848ebb02720a9c22e8eff087e1de4769443f800242f43b98f06854f010c35e85ad2b1904261c2810882af000c031868b02ae0a9c0218071088e5ce409780e72cc2099c0fe42a782ae08dc10f94971c25015670f844300a90a8633484e2846b0a0414387df1c25055e0008235043e08dc7698ea5054e386a031c00100c63c0c3db8ebb02ae3c041508e1b064b08d410f8ed31d4a0a9e3f590bd2ead0a860ab8f010f6e07ee11b8eba82af1edc75d86372a861c24b228e1b043a3a9427a910280c707941ea977100c63bb479586370f6e069c7608eab043a38840218071088e5ce4bb981fe80c7018c3db81570f6e229c79d41579e3a1dccbb38f3680c70e2c1c28063070a055c74e822502123cf20abc385043e08dc7098109888e1914b9c40e19c1e5d42057c38b070a018e9d587de8007000477e97711e1e000c0008efd2ee23c3c1ea878d0b5a169c0f2863b27a25524b3c405d8f1a1e249c640039e2a1d9c3b98f172eca3c32000c3f700ba398430f800100063c3c0318f15015e38ec07083f70b5a2aa2057c05d1cc2187c00080031e1e0fdc0318f15021202bc7888643079a002c0fd8e73064e055a0fdc62110be4ec42448f150f1239942958c5914d6374c3468735112d042613580e0815f093430f805d0002000c787862100163c440578f130d061b640848e3b0912077e9c8885e8213000402e80031e1e0fdc730861f00c6042478a40af800201741fb8e610c3e000c78780631e2a02bc71d810984d2038675e8237043e387475387eb27d502be000805d1e22093430f80031e1e18841fb800b071616b41bf80a10072122442f827b10ae39f43f28ea7044a088c70e8ed51de6394c04b8105015d018e310800b0b5a18ec0708ebd04d6219c7888e3b0912217c42b88b5021209347068f131cfa3a9c112822300c5042631d81fd03f6010c76a82391c39038611b823500c7387485e8ed4800701741fb90610002017431893df0df63c62000c61f00ba3984005878d0f1607949fd80030c62194c30c8015095e07fc03193df002a0e2c1bf85a70dae1bfc37d827b0212120c76780011cb605dc21f80e11c55042637f80150b4e3b0c79f81771d5a087471180e182524d44a0740638f1a1e2437986b08007187c0018483090a018c79595671c7d018e03193fb0c3e000c2428e4a80c74fec30f800309061214031805d1cc20fdc00585ad04d61c0c73e8f2b1c823ab413488672ea6088c3a6863b1cae3b6c1938f351cfd018e02e8e6107ee16b46f48f2b1c822aa47254003a7f6187c02e8e6107ee002c0018de900c63cac0708ef91d8205dc3748eab1b56086c2318467033e3b62070cde91e56189400582a11d563cfcba987631c7d018e00193fb00ba39841fb800b0f1a1e2c1bf87890712018c0708dab08c6119c0219207054e3bcc36a85fd033657c40ff40e1a7f6000c03182a100ba39846f483f70b5a1b9475682250446388c76d8ef30995018e02e8e61000637a49fd861f07ee002c77c8177169a509c429885727aa21fc08d915d09da1b947564003a7f6017473081090006559c1358e3f1c9a2d34716400382121b5c9fd861f00ba0fdc00583250e06393c7958ec11c7e000472a81771d56087410d8e211db204a476b95a680031894031811309da077c43e887b000622cc9ca93d50fd2000407085f9056e1a6a727d3fb064a1c0c0848e4b80ba0fdc2d684cb169b01741fb8177169a01247278e9d046e08d47098e4b1d41393e024805d07ee089410f82231c2a3adc725c06b02523baa5a6ce33043e38c2192c10927f6017473083f70b5a1c8c73e8b4d1c9a) (ReplayFast.packedGroup 6 0x39c08181090ca601f2084c00b043a3ab4757956704e238c2081c3f709a636dc71040e7acfe19a4000805503b1002e26980012c7e18f42d681e50016038408181091c42385408684c90cbe039a086ce151c42069c073410980021f84345838b06fe038413d84d3021200040ec805107a616b41c485ab03ca132c0358099276e5cd40048152821300043f084412e7203143e841038002134cb1f8083aee236da019c5a72ca9002e019807f09a60004b1f808301c25dbc005846b0005038626980af80ba0002005c6530015020e0018669006601fc26980012c7e1014235403389a60004019805daba61f9a019c0012c7e00cc32f800308aa076402a80012c7e00cc32f800308aa5c9a02ac07f07160e14271823721d500ce0008003087a002e269906080071d54000c001292e0154000977100065c9c11282371d39000e02e80012ee20154001800b01063bb4019862509064f5c42b887f015e1e2427584ed0bb21b5c3e08f32815f0004bb880550006134c730810d022e3954ba98e3e8107000402a822504725d8c750407d843a3aaa02ec0012ee2015400184d31cc216b402e826b1e56089475687df00fa2ed414f84cc80bb0174000977100aa07947608ec3044a18dc0d38e9c80bb0004bb883d500aa000c2698e610f16079411b821d1e563aac6f4805d0cca1a82000c0550006134c730800101063c040578f0304d607ea057c0011dce020c78086210006134c02a807f08ce0f2c730800b0b5a1e2424197691b5a29344298239044a3b4c75295491cfa3c1c78286830c825a7a041c05500023b9c019800309a6398400581e50c620384781862509064f5c42b88b5015e09340418f0502061b5c9ef40838db6020a057c0011dce000c0708f0309060154019800b0c4a4f5c429863107961e343c581e51ce212bc00a86190cb205f47528f0704420ca476940558006134c730800103ca015431897711dce02bc0708f0309064184081c78d0f16194c30c8a7f0df63c2a070c0012ee2000c2698e611bd21c1c78540af80020154bb880af1d76000c2698e610dae1ba46f48f02815f015400097711c3623bc1268ee70c62000c2698e6100161e342d681e504d6219c7818e390c4a120c42f8857116a02bc36b86db280e3c12057c78d0f16020c78286530dfe29fc30c40558006000400580551dce386c78080e11e06120c37280af1c72509c42b887f023613b2057c0af0086000c2698e610b4e07e2057c0011e023aec057800309a6418400184d31dd10386000800309a6398413583251d7502be10f8ea480ab000c2698e6103ca015405780e11c4618dc13581a72cfd039e10f8e1281c34af41ea800309a639843c581e52ece03843b9876d1e6e3d046f4805d0cc21a82070c3d50f1a16b42d381e51e3a3c8431b876727a23c92057c05507aa000c2698e6100161e341c5878b070a07947958eed1c42559c31b826b1c7e069c30c8ec1090a3aac32e811d1e5a0ab41438caf01222c2a02ac055015e03840738f2c81c30e1408180e11de1040ea4b800309060f542698e6100161e343c581e50206042432e86190c76077c75882350ee63aa211aceb10896066ca348e5c83bf087c1118ec71d6e1dcc0cf8ebe82133abc10f8ec48207000c24186e50016039c75781031e3e042478f800309a639842d385ed0bbe2d7c088811b1cb25d4c7214109820204cc72180390bbe13ca081c223033e3b72073c38501c3131c0e540af80aa0f543c6878b03ca3884712865d0c3218ec71380638ece1dcc71497651c3d0156001800b0d061b6c02a8e211c321874320848300c638540578e09284e214c42b88b510fe1a640708e0b01ce384c14f87de81cf38641e581e104461f2470b87352ebd038636d86b8815f000c35e84d31cc25d4c12540638006015470c84831c421b6c35e868b09a639841c58385056a08d438e8cbf02060ab42718077274e55242fd8e2880ab000c36d86bd0d160f542698e6100160dfc2d381e5008601c402a861d00c60ad438e80e1090622c46d5844b0206039c0578e3d0c761dcc7224103856a1af41c5838505621f7c65f828928dd038615a80710db61af41ea838b06fe0e142d380e101ce0ac43ef821f1d45039e0948099281e00a40b281bc81c30ad4345838b06fe09ec71b848704aa317a031c05500061af42698e610016038431d80630206112c073975c820716b4ab1973881cf000c26986bd0d16169c3c4844b01ce1c6c2f687be81cf038431d844b0006120c00584d31cc2018c2fe80550db61af43c48de11ba2039c39b8f2081cf000c2698e611ba214942938e6d03323b7c1118eb104fe092a031c6db0d7a1a2c2698eb90e3a3b1c2418dab0896018c75f40e180aa010c00186db0d7a1a2c1ea84d31cc2002c3c6878b03ca18640fe80af04d23ae438e8483080a36aa057c00103ca038402181fd049a0f540f285a70f1a16b49e8861d0006120c70688b72762509c9e78e4700761db4735819b1c5d015602180030db61a0c345800b1dda189424180551d8202bc0fe8867049a077c71f40af8d16000c36d8eed09060154760807100860f541c583890b56079431d80af08965af4b9c8029026603a2057cf2f00063bb4241862507961a0c2698e6100163c6c29283df14d6214c05787c90c96191c75587eb1e6102be29287890e6a374a02aceed0d7a)))) (q (q (ReplayFast.packedGroup 6 0x4494873815f00be051c0d980370fe645f43e381ff29a223ea21fc42d082a1044305860307aa07e493443e787ce0c940848015003a10440498449053e110c21f429f8822042400e80150326024c192860b0c060f5433c94890a2e15ac14f444987a6112420a8421257511261ea83d3253a10b4970444387ce04241ea83d302720f14afc443f87aa0f4cadd443d8b9617ba1f3c3d507a6471a1f2c3d507a60f9494a843325210f96210841b25410f7e2e485ea865b182c30181f8864f28a41ee8a2e864b104430586030cf60f7c00e860b07a64f0c19292ab043e473a192c109002a0074208809307a60f94192812f28ee0cb4301860b27860f7c0ff83010792105c8f3906921760784034821b24f6064c85e832722524c34876852b2bb50f9600e860b07aa4f0c1ef92d3043e475a1efc015003a1044084809307aa0f4c1ef83e72526487c969813908524b1a1efc0150c060cb40fe801d02121044049860b07aa0f4c33c82e7243e141c1f2432d8822182c30183d5065a0f7c33d92d287bf0f54196917b07a64a4c00a801d021210440498429258e04e4115921e865b005400e84110212024c1e983df065a0f9e1928139246e105c909432d87be005400e84110212024c305860307ae0f4c33c843d07ce1044301860b0cf2005400e810901260f4ca3b81392a8a143c13c903324260cb491c443d8822180c305867907be005400e8109012610f4a3b81392a8a5b8a21ec10907ae0f4c1f3c3e5025a1bfc26643e5a452104c90943df8822182c301867b07a60f7c20b822b22e10f7e305801d232a084c9e191e686fb0944835432d89122682192c325253e105c9754325883a104c95542a1882209ae30593d282130f4c1ea826b04fe104430586030cea0f4c1ea826b021209fc38995ea84ff540c2118439085e4a52135c10904d60c94389827f05410c961e983d52bd509fe1ea83d304fe092e20a84211f690426084824a854f2a6c39d89f685430f541e9832c84d7180c305841104d60f4c1ea957f0cea3f62135c6030c1610441ea82a1082a09aa150c3d307aa104430586031f5e3ecc21086751f690a7e23a8aa50ae62a4213fcfaf04e310b47e1426b885a19d47e1424b87aa0f4c1258fb31f82104c7e6424b87aa0f4c125841f08564a4a125c3d507a64a7c20c92c6847f5b148414235877e072a119c6fb093908362e3953284070f5c1ec85e70b5d07e63898674821304241ea83d303f107ee218965c83f307e47d7841b1f6107e621384151f7d0426217810883af0b8c0eb41df8b8a403caab41a7812211920bec501022d05ee95285e92585045e1ea83d701e2132a086c4c1089104261ea83d3086a108c94841038a560f9a073c03f2ba102be91d8549221d020e22f805a80fb17f430386b480c71964317938127790186030811f021e3d52030d09d02163e5a02ac3a10d2216dc3cb40518fa203143f0401f8cda19bc6e1400b8586451a001c03d07c900060058003003e3c34000963f03b2015476a83291e2a1dcc3b4805080ab1dc43bc80519e2e1954787401f8002014431e93b480170004340801f0006002c787401f800211543aa400b8016000c76a97672e85002e00180012c7e0764194800b0cc601549f68001003e229cb1f800b0cc63d1c000801f0bf20156000963f0016196402a400b80060004b1f87e100c2083400580831e1d002e005800300021f84030820d1e2e076419487671e290186005800103b20ca4030805500c6229c03e80ad833e38aa03ec00103b20ca4005806100aa018c4538eb500c2089402a406380064fb2030c00108aa557403040558002000c3408f0e80170004001963f0caa002c02a8f0f114e3cca02ac00b015e229c75a82251439002e000963f0caa000c3f0820d1d7a3a9c10f8f0e8007015426980010c7a0f4c3c6878b27c22b2c26980010c7a01549f0906109a600043f395d30c7a01549f18003102a000431e84d30fce574c001800b00fa039c3ed817b015901763ac80068017000431e805527c24f8c2d5963f0cb6159426987e72ba6000c00587e107a61e2c0f28063217a040cabe805c80fb000431e84d30fce574c001878b0f1214a43a1807c82073adc1118e9c81cf397c10f8e5c80fb3b1c10f8eb080c71dcc79b8ec70d5a01763758de7043e080c752400380aa002c000963f03b218f43f083d3070a16ac02e800308b2115c7958f011e36559ca668e3f00c642f40bd823f1e5e39a43f385290d5a01f4073865b1e62159429f81b317f9039e7558ec107160e141568f2d0dc603861438cc880fb134c3c6878b1595018e02a8001000611640058f2b299a3b0402e84d30c7a0f4c3c6878b1db2086c5658eaa80bb00041ed977480ab002c000807d00c6015402e97712ede5334795405d800258fc7818f01299a196475d821d1d490156031800100fa002c02a8f03299a07ea02ac4d30002017400081d900c6079431e81a70cd20152031c00103b20384194807d1c36389cbb880631c41038603e80010c7a079407080e71c365dc408640e781c201f400080e72ede3aec1198ed281cf0a84070c07d0016000431e83d30f1a16b42d381e5299a3c0c76d977127a2039a03ec0e100f9039eb998f2a80fb0fdc269878d00020f4c3c5863d1596002c000963f01ce040c03e8ec31d82559c3298e3304e23b1203ec0012c7e) (q (ReplayFast.packedGroup 6 0xf541e9929103f64b22271c3d707a61bf4379974e887f21d4451429f83a2250a13dc5192b06548a0d3c6a9291904d62db85b51505017e2dc85b512d9009e51d802709c627bc09a86030c2a017c55e87bf034e25fc3a1816d21ed069e56183b7004e433446f861f267e13d202fca9115860edc01384e313de04d423d861f12fe2a942df88ec804f04d430586150e6610fc55e80271586187c3ad87c3154a1d4402f90f8804f10fc55e84e313de11ec4bf8015004e008c00e941512721464b4a85c3034e0e541d481350c22182c301861507a62b0c1db861f154a1d6c8cd875111e220040da80a10152578435582e704f6001c548858f07064f0c14f80912c16043230fc3d5030a5692271ca9109c62af439e85bd026a0d7c8c482f51425138e13984e28c3b543c38787ac8c0f16fc276c73b26c1138e1808135004e005450984ed1522578c0b9873b21ea1d5c2718185154917ee2e883af291a1eac27945f9875a1aac3d345eb83de0b2c8a245198a1e080e2e6820289eb466c55241a7806e069c52e44f38d56566a23ac2f52df50f9635586cc83830ebc0e0413587ca11d409a8197033e138c27684f30c16180c1ea83d3082219bc33d8fe32572106496f44ed8c1618543ae413594760d8c0aa83e508ea13b44bf81b30c16180c1ea83d309ea06840488a5d0cf619bc934925d207a104c09a927289eb0f9423a860b07aa18541e98195030a284c3b08aa50eae49b47d59261083213ce0be8a5c89db28ec2b7860307aa18541ec94ef09d62af453c85c114260ecc1ac84f313de1d1439c88990f2223943a787570faa2a943c184ed032e15b2279cabd14f21704aca89ab15221cdc165844889db19a41ea83d324d6497c94684170f8a297428a809108cd13ae2e794ea89830d0c936447587ca055449c84750982065c1a78a3b0ade5054a778abd0e72138c3c885bd1521138e3a783d507b215b4b638a1289830d3c49c8a3b13de505450994ef2abe0b5c1d98abd152216c4257c737089111d649c8a3b07ca15bc0aa861508ea27bca0a94ef074e557c55e95f1152216c439b83812a4e284c1b18aa50eae1e4223ac93902aa28ec1af83010c061854a0a94ef157a1d1439c87bf251911963e1837088bb0d6c10291ca88b7454c89f821d1ee511261cb88868887458c90043e7873a4dac87f43e587ca055454883e713de056ca77897e87cf00dc52e860b0c060f541e9847b07cd0f960aa83e515210f9e1f3844287cb0f541ec803714ba5c9430186150e860f92221d41512710f9e0d3809108850f96509860b0c2a0f4c55287610aea1d5c98990ef0a564ac202fc05f04e71e242e8936480bf009c00a8a9102e60ea402f87a907ca173453c405f804e00540b98a9107aa0f9c0cd8191033a56943c48a130c160f5c30a83d9154a1d843ab844904e6017c53c44498c1600741e9926122460cec10891d284e72a9450987570b1e1854305876104e60e040e4427387521e241eb83d9065a09cc224845b0912001c3cf85ae88931e2424180070f3e4d92139c479002a008c06b844904e6120c003445ba0ca41d422d96a68893284c305801d002a008c06b826927860d6c02c845b24ed0f9e3c48a130c16180c1ea80150c2a0f4c011803714ba0f9c55287610aea1d5c95893650b9a1e7c53c80070912120c83692f101a204d40d384438cee11a21f3c03714ba0f541ec972487cb0f541f282611426182c30a8aa50ec215d43ab931487cb284c3058615033a0f941ee8a5d0b162a943b0875707ce4a3a21fc73715210f964bf83d325861cec4f783a90f4e0f94871843f032e06cc0e4904f0702575a21fc3d324c6284c1f3c35914750f961e983d5253a182c30a819b033a3ef4931876b0eea4b1495d88132552107ca5c8a5c87931cdc39c89e4865b0cdc0ce8330853f122429581b4846742942f041a787aa0f4c28a81a684070f5c1e9950882bf080c14f851102be08cc2f943259292073c4c74203840617b4281829e8407080c14f815f07aa17cc37d941e8407180c14f803714aa172453287370c2a1d0c2e38a510b96259c2d380150046080c28b892101a2029483b429f82be182c301867682bf057c0fcc5c90f124d920afc1f902be0f541e984fd08c507e60fc83d507a60a7c2898462853f521c01b8a2314c24d64532907b13860b1c53486bf022e134c28688d514a107e687987b903f2057c135c517022d07e61ea83d30a22118a0afc0370c060f541eb861507b224845118a65039e259c13094f70b9628043af8a5b13ba1d142d787570e723d02084c5c729b502be115821323cd025e057921e806f00dc1928581145d00e6911914904ae40ba01bc325006e00e415083e480730c9401c8421006e0f9c1e981091dda025a084c411065a0f9a01cc3d3006e0f541f38ee70072025e10183250b0616045484039806e1044192826b07c900de01b8325084e10b420a83e7021210441ea80391e024b2409c8719040614641eb83d90f8a017e2e685ae8073182c301864e806f0424208801d002a024c1f38325082a10b421384110c16180c1ea803700720f140fc922080730f1490e4037864a109c21684150822182c30183d5006e19ec9644037806e0c94216841507aa47fc14f9220806f042409a812f064a10b420a83e707aa10fc14f90b307aa415404b80390c060f2400a81930332) (ReplayFast.packedGroup 6 0x3a6c13d95212ad207e20fecee500023a6c0fe827b842a3ad20fecf1928a607f4799841d292e3c2a0fec5ad0ff21332031c0011d3607f47729649045a08541138e2b1d6a3b3c037804128e655a4a90819b00c604e40fc8f271df6109c78c41fd80023a6c0cc8e2b0462085c7998eb510aa0f820fccf3b1e32000474d838b0b5a0dfc2d384b11c9209f4243825718a105f60a6936906f206f205fc7890f7902d600a80b5017d057e00a80bb26b904d625496f90f59036606c813520ba120c8234135890e122494f40d9a5da41ac24292ac803b0e449cf40158c16185400e801502be16242e594f72bc61d6c0fc864526ca0a9c7a040278ea2504200ac015004d00de39b932a802b0f5c00a81d5003a25241db861f1266553413d892d0b661d448cd941111e223dc48788e110ee11ec45d958b053e178200ec01507ae0074013864703aa240200ec01507ae057c2c481f90ade0c9409a81cf12f2256c39885d701b1005600e817d003a005401b80270a0a127201bca23006e17640fe401d949600740af80270baa0f54517861f0b6628d42b885e1113e4cfc2ee401d8c3e27f451a85d7210a23c447b88e110ee15bc14a801d0c06009c1ea85e10b6e16d42d994c514890f5648d801507aa134c26e91d51451180ea7b81f913b628bc87f8a44852b258c5258647004e057c2c481f9146a191414a8a45145e424c2eb90728bbb42144fe458f8e6e16f4476453d8f86560a268c5491e8d0f5e00a83d507ae03c4268451589c208cc9c444f59d8a08a471244e385920ef48a344638baa4e221ecc0c104e90f4e11993ba864f141c26742dfac62085c11891f084c33fe413082270456084c8e2426184c20854b4142a1877a506213dc5d50ba62aca135c25704a248b2106c0011d1e3a2c2928e96822f0e2c321405f883a10dc7d74023a6ea521200ac05f004e045c2e593650c22512c02f8027022e172c1bf81bf04d600041c58611002a008c38087030dea09dc10680d2822f017c01381170b8e1844285820d0dea512a0bdc229042608ac7c1411780be009c00a802302f628a44b1826b01a2246c0528a4b02be182c30a83d30b12163451a875b022e1d44826417b82f609ae02f802704d61842139d131228a08747b34261a3620864901417b864a017c013817b02be04d40e7896d0b1a13644b3417b80be009c0af86030c2a0f4c0fc8135039e25b42c687310e8625cc4b383dd02f504d60fc815f0ade250c2c48933125a24542eb873701b30d6411f405f8c3e036433386bd04c2017c13d827303aa28bc02f82610baa04d451a85710bc109ce2ea83d507b2249c48d85b5076e1ed447b88770bc215bc01b89212e4a553208bc3271445017e02f81170d7a09842ea82a10c221b3c48483bd0f6a23c4470891b03a6240413989432b1624b2150c0d909ba0754514429f92861374541426184c2292a13dc05f022d098602f81d5022e252202fc61100be292c28381d51291017e2ea80d90c221c0437b805f09a61af41ea827b052a1ed447b88770bc215bc1304295876e0eec4fe427b8baa036430887010dee017c26981350bc209ec0ea954d0a2a426a13dc579146904d630886bd113e4cfc331405f826a523402f4203a2ae469c10f914283fb187c2c740d9852a18441eb83d301b2138c2e785dd2e9e12b437a86f9246a4bf411595670009036630880d904061c0413d40d98c220a7c06c850f0c8d03663088295003a005415086fb01b2104427a81170125036630882a10e061bec14a829f08c60f4c24081d303a20a5423c8603002a07f41e980d9254208ac90840d98c221b5c06c8857105a190497a922b04a608a410982df1f9e14f48f046418c06007430a822b043246d49d3874327c90a86308829508c60f4c240860307aa0f5c15086ff25fa39f4433955923c90a8614a8611053e118c39182a1052a48d430881d103a6118c98183d32552120423c86d70c06005432081fd800a07f406286468c83094c11480d904263f5c42b91e5105a45bc14082de88c7184430180150d5a1bd437b86f90de648d497e822b03fa001214fc9890b6e18444c785d5052a0f541e985dd053e1a2c35686f50de6253432083a112ce1e5c23188e90ade441a2eec4f90c210a7e1e98481053e031448081d512c50a7e08b96be852b18441eb83d309a6080c2ee84ab2e9e045c14a894903a2263a14ac2950c8e240214ac5b1053e175426986110d7a0f540e887310d9e21044a980db077a1ed447888f5024a238441582950f290a7e14f89888bbb134c08b84d30c22080c34586ad0bba193c4a181d51489193e2db865f0f2d177626983d307ae1844101868b0d5a177432785cf095a028446f88e7267e208c33689b51496542cb0389d28cdb184435e85d50cc71ed41db83bd0d9e26fa32fc3970742266a327c6110d7a263c4c4894d0baa16dc1d086cf0f2e254c46f83bd23e51776308868b09a6080c35e864f2aae17740e888df267e197c4a487b50776245232fc4d3022d193e26981d1022e250a1e4c3c90c9e4c8c3b592868c9f1d9c3ba928e87934a34998876f26410a9e1e482a68c8f07440e9891a8c8b28343a987571565190e00082768c830f541e992a925a2105c97e463daa26102a308c6110c164e8436a4625895a12042e686b28c430e5ca6544f587aa0f4c27a9515082e14662128fb089eb))) (q (ReplayFast.packedGroup 6 0x2ec0588009097703c40e341c5877e03bc0e24445877e11121ffcd3529ee33b41c88d6b07fe12ec59b85cb142a0d7c2f787bd29de54ec1eb8165077e326416288ab1aba061414f43ff87fe35a425d8b371a6a28541eb83bf1ad6326416294f70b1233b46ae8529872250da1ffcd551a6a16f42b794f70b1233b46ae83ff0ea235aa292c2b927b912ee6aa8d6b142a12ec6b494ef2a764e0c0b280b109a2057a27ac73b11d9134600480eb038d12ee2e594f719da43fca838d5d11be34d41db96e0896716ec9b78894896343fc6aa44ab89ee17c224ec51f031215a2229c4030acd11160e58015039110361d487a887ff1ce41af879087fb268c0f789e687c3023c0458028808f02640238014837f072c1bc81be87af17241d781bd1b5254ec0e581c9013200521eac65b272e1a1403140038c52149c001438b8d0a197401e4387876e175c848855285470e1c1514389890245e4002437b8a36174c2a6433d8b8e14342f84325809612a41fa81498c721eb200ac0150291091e00a8246861b0054b9a42ad802a5792153c015225d002600a8008853f0054b334295802a1b4213dc0152a7d08de00a957c845f0054b0e422d802a588a106c015285d03de00a80f683fb005422241f9802a1b220fbc0152a71078600a953082af0054a9740bf802a4dda056c0152819018e00a93c8807b005430c4029802a00a2019c12f2c010006019803d00c60e140e4800106fe1e241c481912dda0cbc35d8ee281035b4cac540678b7a216a031c063007a00cc3c588db2c51018e01e80330002019c0318e8880cf000411782231d05018e11782191d4100f6031803d0b5a0f8403387bb017e4efc37d84c880cf169c3c487bd28521c4c2f6403d806600f40008e911db2089c760403d80023a440198ed9007a08b4710403d80c600cc01e8f0f00023a4476c837f0b4e0e241f0818d032a0cbc73481bd1e3617b418685df1a0a2ef4b0b81b3115a38fc79895211d560cf4675403d80020dfc1c487190272019c25d80711e5a1034040803d065e05bc049408180e204e40008e911db20c34a6e8e68807b3c6c09c837f0b4e537c0c68e69037a00f477685271a2a345c35f93a11901019e38c840d1e0200047488ed906fe169c1c48f1b07c206341978e69037a0c3401e8eed082a149c681403d9cd20004748838b06fe011422983ef1e56128471f827d0366095c5c3403380c600f40198081015a019c71040ad8f1202b40ab8ec0815b00041148e9081030204019806303c202b474e935525163b243b68ebe815b086405641e180c60ff401940ad80021e240ab8e84806707840568033000208941188e8283c3019c01980ad0002384c10c8e10806700f403180ad1d5600cc0008e91033e085c71040ad815a0e140bb81ca815b525c83040838456084c755408180ce08dc000822b1c2101be000821f04563a0a033c38526c500f61c2803d10aa072201ec06300ce4e4c01e87130cf900f632b85ad0b4e00f4a35867d2ade515c255871500de3afc75e8ec31d723b1c24184270a4a369a037c38b070a0ab432b867b0c3600041bf82770b4e16b4a3584ab00de1334a2d8081010600141098ea6810700040418e9504263aba041c00101060a1c109820d1d263a2c2418cba81073ab47518e31084e22c2040c0011d1e084c754406f87160e141568081010601bc0568f0d0856387a056c42f084e3872037c06f00023a0c10682871961020e00084f51d2900f6bb293bf0cae00041c5837f28d6405cab794570cf609dc30d803d01063a547418e931d3239d47458e97050e192c3418065079607da041c5a70b5a12ac1098ea71d663ab475182530906318c3a98c36807b169c2d684ab00021e2474e8ebd1d863a147628ec91d7239dc76381e10c961a0c241803d07960d0c3938d4d112e1cdcace40819d46087470c406f842608a4709406780c619f437d871320c1018e0008e9b03fa3c2c13d8f3300c639bc0338efb0c520a547938415117e214c9ea806f1d6a01a4a00947b0a720a9c7a3406f83fa3c2c13d8f33052a3c9c0318e6f00023a6c0338efb0c52105445f885327aa01bc715852710aa0a7c3f58e8109a236c2037c0011d36085c48e8eb526aa3d1a033c27b1e6601bc0008e9b00ce00bc32c8eb5042e02b2033c01503fa3c2c13d8f3300de18bca448f470c9a018c73780011d361e343c585ab1e4e159429f808300ce295c431861906f6196475a821700d238ac0c98e8106860202041cf2704f63ccc0fe8f0b00023a6c211841b03f238ac78c8eb50426020c76742a78f1619543ad429f8b560a7a033d40107fe3ad403388551d010a7e42a93550ad909ee14f8f2704f6000474d821904623ad43f58e2a853f01bc0008e9b046202b20fec0011d3607f47998219292e3ad20fec0631cde07f47a380011d360dfc1c4865728ae3d1419b8313053e3bec2958d170ea6339a14fc0151cde000474d8f4506260e241bf83370f1a1e2c317802f0c323c9c29489e2852b4a2c037427b8eda3d1a0fec8ad07c101be77280011d3601bc1168e2a80df3b940008e9b00de089c76741f9802a079c3c6878b084210547998efb0cb218bc30c406f83f204e477280011d360e2c2d6837f0b4e0e240319649042a39bc1978eb5061a548403795691c921fd479d827d09663ea477d41f9800259240fe8ee50002) (q (ReplayFast.packedGroup 6 0x183400d80f10e6258f4282858d0fb7103c267469b8ba21eb430286170d3505ee306860502f619dc101c1e704061f6c8df821924891f6e109822b23e11a6e8a7874882f71a6c34c817b03ce07947b28193097613ca0bdc69b09e6183430286770f861bdc40387db0b92079c0bd819f0671201e309860d0daa0794109821f2342126c14382d913911f6e309860d0daa079c0f2913d2272126c37082bf1391192e0f381e504e6084c1148f7889e7009427989448c83074c49a44f3804a13cc47e89170c8224ec32587da8fc31d4c488464b876e0e5401283bf120a24441ac864b29491f6e012891709e623f41ca86412a4e24bc48886a186b222aa279c025122e186449d86130c1a185c1df890512221b544a282c70d7e13cc3ae8753249a1f6c3f044f3804a24ec48b8619128a0efc4829383014224d4279868b0f865232279c46311e2207c2ea950b21f6240c26d80cd1245009601286a108f6201a012c807075e174408080210f5a0094b4984f2804b201c2e883af0f5a1a2c012882d146e18643faca3d09ce0efc3fa482d900e18641d8802503aa0efc23d89eb138a283c55f8391058a0d4417a93dd108e20563a9962a90270d4417a970e90231aac2624807804a1fe6a0b810103aa545a1f2c3ad07c91fd652389bb147a138e2ea84e28fe70b7416489ba8c3b0ebc2e8861c8e23558438a948c8c3f187c38889d68fd7079c0f2900d2036085481547e585ae0b344cb4025820200842e48025075e1f9489587b90f56566a3f2c0250c320404306860503ce0794a7b87db077e1f841b2867704c11f86a9282ec8fb7181430b94f70e911e36053950a8ccf0edc1da89d08cbb155c2d746418026008415a878d0c821974068449b947a26ec35f8a46804b0094080849b28aa1e342e4860d0c0a004c00d93a105de19dc33385e90b1a024c35146678026006cabc80930ccd1f262c49151030a54a425e856a8f771624b0f47b7872222aa012c5c90f121814012861703d607942f785f10b12148c2d784b92862071c3d48191032e0cbc3a4478d83d2079415a8641075a09d224dc1010026008406780d10d5e1e243028013004a185c238810909ee590c18e85870a46126a005c6130c1a0a941bc81e903ca0b84078800b04fa030409981370f86183430281e703ca071c3c689bb147a27e452382050d7e44f47c382310cee47b23c6c60d0c0a079c0f2861b0b9217b433b81971ec5002e137868b01e20b84309860d054a0ec415a878d038e002c3d384d30a0a1edc3e387bb1316074c55f47c79302074c55a47bb8d7e43ec37685d5119625ecaee884f072a0f1a3dbc94f03a627123d3c1c70c1a006c09e84cf030a0244207400b83ce257c4dd8a3d13f2291c35f8205204a06cc86a800b031a04f2005c4d30a0a002c2ea8a368f3f17242f6478d8c2618148c180cd0d611e2e1b188aa8ed3186c55c46fd93ae186c37e861b0c8a074c55c8a8d06be4cb417a8a0e8ec70e94afb476186be1c461ac89d48d9b09f438882748c37186c2c4860d0c2e06143ae85690b461b342f7413f85ce04fa39ac1eb03ca464a326c0a30c991cc607887278a0a431a30dc3630c362b345578a190eae1c1454e461b8c8a073c1db861b0c1a006c8cd8a09125e1d4c3d886bd01e2141426790c70b1a103a30dc645072a0edc47c884f078e23c447081cf0c3603c449f909312511b36a8285ec8c370ad447888e10c8a50c40e586cd098a1a2caab82bf0c351b360e38235056a004c010974b0d9a145c0a0813f032a508c06b464592ae0ecc4c2860503ce185c0f283590c8a25bc3a185bd0e6e47248b38213089119164c2895706b219144ba875712de1c162de87370aea1e42322c9850c8a25ec4ab87050e6e25ba382c5b706b20ecc22482b5057e0b5c4a786f711f919164c285890e0a1704322470592ae0d644c283b30c0a185c1b2874303ce07ac0f2896f0e6e112415a82cb08b6252c0cc91928e03161c2f946fd92aa074c4f546f783ce07a41df88c28de70e441c989948db317543da46d18f0e090435f8034838317440e046418da2190448182d312751b4648b8a3d05aa265a366c6cd132226ec16989c88d9b1b344cb82c713591b3615c82bd14791b260f381e522ae576490646c585ea0a8235cc80720fd020e120946c80df079c0f2806f01063a42350c6050c2e1d2234dc1e503ce098434cc60d0c0a19da326c1e703ca406c7a482172019116e22d864d2376085c7ce468da26e087c8ca420383ce07941014683812219ea340c2730cdb3e3c10b91b08ccf079c0f28f648cc746d410c922a8cbf24fc39c890a8cbb1abc1d684c48c9f065c25d464d8452084c7c444ab8b8e12aa325d33927b9191e0ba81588c8b04244b446438c26181406683ab0d621312320c2d105ba26b2314c013004a172c0b9461f86a60d744fc461b877e27321f2c2e307c918663c483af26e518560098021019e22bc06946118f864e5a301c6110c0627d2308c7390e762a5a305c9df0e7a29b2301c73713c5177e05380a5173117765be8753166901ee039807b108116b61258fae85630ac4b5780f68b57005c00680d08b4f100caba44d1802e003426844b1876e35aa1ffd3a119320ffc69a82bf0b4e33b41c8835d09624f722d3c3ff29a1159627d9088896321244709383096235a21ffc3ff1ac634d450a81d5166e) (ReplayFast.packedGroup 6 0x58f43b2801b2b26192c16f86ff0ffa133ca8c8299277e035c24d860a8037183400d81eb03ca064c0ca818d01220254197840f0c3e0ff4937928f0a7e4a02305c1e503ce0b7c37f874b006e04047b8960522d6498c93c92810c1610bc431469b8f6e00dc28382e700260084ac783790d361be4381951901ae1e9a37cc0372c7a563c1bc850705ce1834009801b00421eac06b813d0f4e024437c840f10824e5a34dc03705ce184c0f381e52706561409987110c961a6c7b147b781e200da3b0d1f523ca40a43adc257090e26723a5c1e703ca47dc8d682171fd91d161d094850d2e433a385c0052032121c8d5464b83ce0794387870b05bf0b7cb189143044a469a305c1e703ca3d8c38a8fac8937063c0de432d8b6e442487f4037910e00dc0ea832d0ff2182c24d864b0c0a079c30b93a11376291c4fc8745030a28ac39a89d70e960e7417a873d21fe47e47a1912d11be0cec1a187e08e6b181430b861502da1d0c39a4745910e00dc0ea93a11376182c52389f90c1a079c30b8a310eca1d6437ec20523f500de1968037134e182c443860d0c2e07943fc861513d61bf41df8abf2a4e07bc3ad8aa10ea246ba37ec32d006e221c3fc861513d628dc24d82b5138a283cb8b8a8c806f0cb451b849b006e221c15a82e3138a0ed43fc80cd14ea2a342e0862986c612ba305c32d0c961efa24dc8870c96290424d832d806e192c1968a41159a17643b485cb056a53dc31489f50ec21edc555443d8b9617b438c843c865b221c325860d0c0a004c00d861703d60794010860b29ee186c4af86b10dfa1d142c685890e860c7450f840f065a0e9406789970146412c831841320b11d16305864b29ee186c35881090c96186c523895f110e18343028617144a5b3405289f90eba1d0c3a990748dfb140c01b46b18e6e28aa314d1510b121c642f7460b8c0a185c3258745006e221c30186b10c16171c2e586292d9a186c37e895f145628940ad80a5200d1ac632586030ade162435889d713f228c452383550bae08fa358c64b0c3600dc0f381e50b96182c28185f10e2a1ac40de83790392582c0ca8f628d63079c0f2819d03363d8a305c5ef0e3217b201bc8870c960ad401b8ac5147a07540e78ab5130253dc4f88a150ec20ecc1f38a928937075455c4037806e192c44386130c1a2b349d089cd0daa1afc52086050c2e075455c876929ee1d2c3de8603265d0bc630d87f8806f00dc32587bc806f221c32582b5006e1fe430d895f07464e8424d91330956289201bc64b110e0bc4309860507560334358803706e207541b88a250d1e3cec3fa9372806f181430986b129ee00dc2e581bd0c0a185c3a288a70d1e277c305835f26224a32453c6050c2e229a01bca250d1e181430b8a2b0e8600da453c7450c064caa451c58d2af118561d3816d0c2a5342443c2b50c96245c49f8945076e221c2de8928912f0d7c2244887927e0d8c22487371251217ea2a89348c9713cca2a864a8cdb0efc42f464b804a24d448b86050c2e13cc0e988fd08f61d2430e427383ce0794139864b0cd921fe2c385ec90fb1c343cdc79b28e1183e30786b488bf117ca3b486389065a2c36d946090c30b8c9b8485b8b6e1ce4469889890af0ebcadc48558c5a18ac3d2481183b212023f9c6bd01a109ae13590308aa3175c2a843d987720f62325c2b50c950dee2b8837a8c0f056c30341038076040a125c423049507ee21481fa8c330b9c3f943d78c320f5a1ffc3ff17a1045e1bf811686170e64185424f84ae093a182c39f06091f863c396208c870ee48c840358f0e00d21ecc2bf2bf9091e11b824685170b4cb85422d87720a2a0bdc1eb0459034623884fb099901be15a885500de20440bd406f80de21540f381e9056a190c0688379075646a41ec47c786aa216a1e1c91711fa186c32040d1856a07a40f2827501a20304262868b0f8e27344dd890503aa27142e594f7137206f44db81550e720f0a3e3c2b503d24e8a1e1c3c30f262394419881281a3131435681e903ca09d4009802101a21bdc1ec464380de215415a864307b20ad4a9e43d9929e26ec0e9861b138901be42a81e903ca0ad43f083d900de215c15a82c70f8e05ec30d406f857e0ad442a88110fc201bc51b8a41051207940f483d912be13143458a472aae237c99f93bb13f120461d688108fe70314b0c406f90aa01bc3f085170be60ad40f281e907b244ac30d860d0c0a080c33d8a2b148218140f3861703ca11843a1873708b51f8603786050c2e1fcc3f08917004a049408c8a4110c21fe451587430e6e41dc983850b2d9921863f08917004a29043f9806f056a0eac262868b148e52a451b8a2b220a27e23f0c2c50fe601bc15a8861126a074c47e83ab019a131440896b10d16251449f970311be4cfc3f0913490c344aca54861a8fe70a044308a3d0fe6245a037c06f057e0b0448b4857858628f2037c2b500de05ec144885680df01bc144c3792b1d01be15a81e503d20f6430681e70c2e1314408868b0e0e01bc1d887bf0c36257c5238a4113f21d74aab875311be4cfc3d88287051203c484c406f80de4dca430c2c5058e24ea42fc7892dfd0f661d583d890ab0ad44cb87e5057e240c37b89908de726c442a847b0de5216e17a815890af184c30281e903ca09d4ab984c490ab0e4c1ca894a905b144c2c685ec900f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eb2135ca8704d50a9e0b2815e853f011422c8ff4852b0e4caa0417d8b6e43249dd401588e2173c05f817d070a0dfc0e48015037905f60be85ae84f70ebc3ee427389ee1d1a123c5430a7e446211bc4f723a9011e88c911f0a7e4472001c003008d08be00184d0843f000c1f0420d80060e2a101c00307a907f6001844482bf000c0af40b5800602d200ac003002907e6001968e83ef000c12341eb80060c320f4c0030559079e001974c83cb000c1534009800600220f0c003053d070e001829482af000c13d40f7800608da067c003045d02fe001820c80df000c07b4063800607e201ec00303ed00de00181e08063000c0ab402f800602fa014c00303f9009600180628043000c01e4013800600a2005c0030d0a196c93e400380620d8c001800b03ce079401782610c1a18143418272800700c430f800b03ce079401782610c2e000c01280132da20084301920880430d8c0184013806e004c0184003806e00c40018013874a1852001c0030062187c00581e703ca00bc130861712165b441ae865f2411000e01b80030062187c017800b0026079401087a1075e0ea41d6890b019e240c1ae96ac806f01bc018861f0016079c0f2802f04c2185c01b80252da2080a01bc1e503d2002c0f3802f04c2000c30686050cee1c1c13b806f006e00c430f890b12060d8c765406f806e000c018800b03ce079401782610c1a181430b81eb065e0cc40b683c30e8619dc01287b90c8100de018800b03ce079401782610c1a181433d80910be900c6018800b03ce079401782610c1a181433d809104e60d6c4fc40318016079c0f2802f04c2185c0188917004a290401b83ab074e265c3f2806e806f00c4017801303d600dc305800b03ce07940178261122e00945208037132e1f9430b806f93ae5b440f7863d22a500de00581e703ca00bc13081c3098900c648b802f006e00943b18025148200bc01b824d00de002c0f381e504c2185c4eb96d10c7a0d8401891668387000c3068605293d00de00580130042265c067891712be0b3405187ea805f000c005860d0c0a004c0f481e500420d9410f86992ade1c4c33d933d05e200bc067803708b212040e18997122e0ff451282cd205a40dc24190308387000c10f860d2ade0d940f2800b03d24cf40178614806f0bc41b281e5001607a43068003043e55bc99e802f0c2a004c01080cf0016265c48b895f059a1932017c1e5001618343028365043e19ec04882f103d2000cab7933d0d321c4c00980210282050c06b80370f120ea4b499373065600bc0e181a2805f000c10f8699069e0d94178860d0c0a19ec048800b0e26050cab7802103ca07a499e801301ae00dc3dc86690ade00bc2c5964308de116c515895f146e291c3228a312a5a1e040d684cf0f0e146c3ea85a088b718343028365043e19ec2b7802105e2079400581e9000655bc99e801301221a64389814301ae0d3c01b83a92d261ccc08086250cd2187c379919c806f00dc005860503ce185c0f2874308b61ac40e9861b0ed21cdc54646b18d622902178c3650c0a185c0f581e5074e05b4364421f86ca002c0f381e50d66187c7b2821f01220bc423d8734843f07940f3800b0d66187c7b28193033e1bdc10f914d043246da364c47b2c99087e0f2800b03ce1acc30f8f65033e1b540c986f70c1a185c10f875d0d91087e005860d0c2e079410c90fd06861d7410f46f783ce002c3068617237248dc88886d506861d7492146d593fe160450246158c2a0bc2364c00b03ce07947b291bd2372067c3b691b68d6727e4005860d03ce185c523875d0ea6087c3599243043246f2359c21f03ce084c11591ee843f002c0f381e522aa469410f91408d3706e433cc3790391187e165806e8beb0d8c139451184523e32226c21d1ee9000e001800b00de0b2c16682b70c3e245a10ac5110be5000e001800b0d91000e001800b03ce07940cc831a8407180c8a980318016079c8dd82152411000e00590db03ce002c0f2831b0d92080c8df91570c1a181433d803108221184226921b247a489c001865110a64f542fa81932229199e1de93468c971f149254645948e1d44518463d8e72275a279c5cb22a10f0e322802511f90bc617883c311fa13cc0e9885e85e300941784625801618941db86670dee2512312c00b122e291c1de861f8dee26ea309c5c90a2e5102305c16d2d55169e1d39584899f16e42df8a8c8817102c31e92fd08623f5a225c0c30b9e025607881be806f19144af401b854a133a005c01b012a00dc9d0958f00160baa04ac01b006e183430281e703ca112c04a81330c15112e00d80370c1a18140f381e50272140433c82de812b00dc04a82e10036184c306861f025a1b543d34095803600dc30686050c9604e409681330cee02542d386130c0a1ad422545a78c0a1d1c2d393e10901169e30986050d6617349f093cc812b184c302801303ca025434c91a70d3611c42d3831d0c491a6e0f280050c26181435a91ab0e161b9453d464b8036187e306860503ce0794305c67705bd126e9d082ea8897112c10c92fd20e21d6c98e444b83ce1d821fec99712be02a451242998d2e50f4a42401b8f6e00dc283860d03ce079425d801b100e1c0c37f915f0be60b7c420844b2345006e34d87bf006e563c1bc87b70976141c173860d03ce004c30b81e50042) (ReplayFast.packedGroup 6 0x21b444188c50716077c378468d812a03f454286830c4a0edc2478a730b96541c4cf94ef02aa0edc33583cb07a20f3449284e514de160421d886910d621bc99f8883109e14bc1c582950b221dac3d940fd89a21a0c00086250cd61b5c2e583cb019a042425584f708e21ef42d794f1270653bca9d814d0172004c07e8523033a180430480d50e5e0c7433a925d256e1dac95c40fd8dae544432480fd05da1a3416e95528d1b0f2c1e6922128f2483a341c6250d06196c54f86250d06196c04a849328362a542858a6e8d071a0c34686b10d322a52358c35f29ee27ca34cc6250b021a0c066868d135e2b1ca78893d05a253bc0aa839315920edc1e583c7109253dc44189f30e760e2a346c5cb0c4a142c34687b9159e0edc247915115591a3628585368d07025453e8a810f7252a232fca6f0cb716041f04641839e2492312c4d1012a293c084856f14ce18f42c48a588c1b02545374605807a071a25fc0010b5d123e2bd861a812b181425f8a9f012a172c4b881cf125618f43064095891e02549248a948c07172430144bf8c0a123c04a8641097e17243dc85ed159218f45539529030a429c3128983039e141449e4625a70654ec04c81e4897f18142478095097e492430285cb07c22b3c312863d2c7a2ab2320c48f012a17cc2f785c90a0612fa312c941039e261a310c3cb07a243fc39e93e88c0b18142c0862109a2247c268809514be123c0e789650a06506a310c4d10b0215d4b1e8a588c0b13445298605125615ec306d63d1511181604a8a95091e073c28186048c071ee42f7448f891e0254564856f153e0f84a2a8ace86570cac3fb45938e720d7c2e084488a6b24ac1f08940891f16242b780950c7a2a9c24783e128aa2ab2247c56f091d13160ba84ba84cf0fbc1f6800d04cd12fe54a83e1158d124e2b78589091f18f454441df8d161ccc42b409583be134404a896509ae26349d08951058e1afc33586ef11824cfc7d08958870f19ac9bc8fa0812b02549c180a107ae0efc2e486d708f213442478387058e54eca779383075e1e241e583cd02ca07f419281e1002e02c423b818505da16bcb95920e870f0f2c4e0899309ae0e1a247c09509174e0ca9d94ef016e07f60b281e4812b02540ef898703fa122c2dd8a9883fb02540ef89870b9621c443c933f104e07f44d986930726123c0df93a101e2273c3c68940891f26cc05094952742273a0fec5cb07564cdc05b81bd018e07f44e78593159d122e2688a6309ae0f2c1e7848b091a1a4c0509337136502560ef84d107960f3c34785c1072e532c30688e710ea122c24984d70142259448f85cb01290e1e34982d3091e57a442288c883bf073c26881df14ce251c26b8505097658f41fe8a1b15622b3c2e48339032e1d7c1ac875724ed077e9d081cf0b8606b426883d1079e1e1c0ef891f120e135c35f83fd122625041c389310bae422c84243878b92134448f83cd0b1254a48a884bd097e4b5c2c0892a83bf4e842e181ad08f213441e883cf097613141c3868f107e077c2eb818514b10e1e0ba83b7139e1afc0c283871559131625d817501e214141db83cb079a17242f6856f098a135c29a866b087514d62e183cb079e21ac439848d0142065409e44c589a216242628a5887fb0f2c1e783fc83bf0f2c1e784d703bd0e1e1e883cd0bae0e1c3da875911e2285c50188e10c411346301865b0c06144c31286d70b0e13443208ab089a3180c28986250dae134432f87bd0a6a17cc2b7863c8cbf180c32dc5c91059161e2c3887f0c9b17cc322c5c90f79189630184d10c4a14d4320c6030a2603c432085870806238a320c4d1076e180c25d8175098a2ab45448a0b07c2562c3a9856f11be592c39844c58bae466c80984c48a6b0f2c1e88acf153e16f41f0958b0e6e15bc2ba88e515622214048818507aa14d2312c5c90c06144c83d85ed10fe184c4e5856f154e2b241de861a8c0713f4301460d872e170430a46038c06163430686250b9255e2312d41b130d18362c686030c1a189231ec3b70c3518963cf89408c370f441e6861a8c3f5a6c8cd46038b1a180a30dc7512336175cb4d461587960f3c26f868f201e532a301c60309a20e5c3068615283625c4ac5952711d60efc4ac884f12a20d6430bc2c527b91856268941b12ee25c42ba83e08c1b073c26843eb8806159cb0a93c50a3a147c37d8ecd01ee0fac05f460b907a5b6a302d41b12e1180e495860309a20f842ba89310bda06142d184528c0713442b783e1125517d6a42869711ce21d424945a1ac7a28ca284c4fd0a11164e7d08a168a6717141e583d121261cdc9f444d1949213442998a428a6f172c2f845338a6628cc2eb878509fa0f441e7853712c206b42e2889511be154e8498a2c8a6f1d442eb83d1079a506c2b793a10a9626f49c788f32c8114ce27e840310fe168cb9244d1949213f426889610a131634a0d44d1835a172427e8a2d0b7e1e1c1e883cf274221fc4de8a332c82175c84544cf8d16215a262c3d1079a1d442a9414f8806053cb27445b8b8e142222cc09102791116347955687fb1a3c0ef43e187960f4439b85bd27d2562a1eac15503450f0e84385a0871714cc2c98536815f02bc34641cd80de07321bfd2871fca08848f8433187720814160828e86570f3c1e8883c861b0ebc2e8970085e301dc8c742ad8b92)) (q (ReplayFast.packedGroup 6 0x35431c80cb01ee07dc18e840523a90a269d08b0e81fb057ca2e40c38c720fb204ac0c3012a074c0e889191492168406180950b7215e407e40d181e2034204ac095158228e406183cf0bae2a8cb1e8288879f025451c8ac101860e541db8363079e211c1e381cf056a0afc1658937138e26a41df81c501de090c15543cf812a2b043c380c3035a0f441e788950b7e2a3a144c1cf126d030e1fe8095051225f421d950f291a18cc061856f151e15d4551847b0e925b5c395944c88770254144897d01862aec54787370aea16f4551952709260ec41df8937147228444e38359058a11221fec289012a0ff455d897d01862a3c2ba8aa3087e53ba1fec0950f1e1efa1fad36710250a2614480c30afe25c2101c2030ad50c962508324879b0ebc21d951f079a0702045c08b2706032605c80c900250f860af9382879718b431588568513030c14485790afe2a22144c0c30afe0a22195c0990346583401f8012851328b40ea84931255053e3d987b50e9e1af40a7401581ea0052061c0c305120cac1fe83e1091e124c2ea84b50b6e0f2c1e78a2d09a22764a6888bb014212541fa8a26896b1e3c0ea8534892b246426e8a268927124c0c295272a521a6c1c0837901d606f4b51815e892705ac0b280e52a51123e247849314e616dc51981d512625344aca80a109d62692249c8bb091f27a42688a888877013c25a935b10ad0f861f08289018628cc21d843f82d605940c281e0887753bc52143e187fa0a2406181d507c22ab41e1893087c30614a93952907020de41f094ef0d3606f44a080bb0b46054c07243e182d60f821fec28901860254551952909262aeca77953b07c3059405f43cd8952215a195c43b06562b3c1e68289149207544a39383016254eca77803d038e03ac15343cd81862ac2195ca4907c22a7a0c4d48505725c520b4c51f031205a4a3e428992c202544be828903aa23fa144c0c32c7a25da061c0c3131a030c24789588187030c04a843e8187030c14483fd0a6653bc2e983cb07a20f340aa816b02ca0cac24a8a6e8a67030c14485330ba60ff41e583cf09ba16d49c180a107e914ce1fe89250b6a174c1e583d1079a53bc0aa816b02ca24ac24ac52f110222242a6848d82ea07821fec5530a6616441fe8913091e251a1fec5d307fa0f2c1e781d5144e13742f084951142266443983ab29ca12322c8c553092702542498a8e891f175c1e883cd091d14ce2a9816d012a14cc0b6859102aa0ff430d860d1255186e2e983cb07a214bc44188a10c42178426e890c8b2329bc26889e08aa7250404a855315750ff604a85b70b8229da144c0c305120f0ea779383016254ec0fe432b812a0ff454785bb14ed0a2604a82890b6216442cb96b126a20f0c55d4289812a0f2c1e883cd051205541958abb153214bc50b8881159e22243ac967a86570a240aa83cb07a21e14195852f110222240b680950c3613444f6461b82ca05ac1e6837b02ea17d607281c6865702545478a07153e1d6419542898bea0a240dc45f5817602c400484ba89d70f2c1e785f487fb16cc2da8a6e8787025454783c313d9030e2e783fd018613ac0dd81650c2b06fc072c0eb01ca004a306c1d51459154e0ea8a428a6727b42688a8e839b0efc0e644d18b7a18821e1c78507960f441e785bd0e7a0f0a1fec09507fa10fe51c863d15810dcea7793832a760dca1fec43f145a16cc1fe8a48887f18f40ea894686e702e40fe432b8ba60f441e6967b06564e3c1b994f487eb178421f848c864b0ebc2e883250382013cabd83f50c6a215a249c09507c228e21a5c205069510ee04a8ac087fb15d407ec3fd06e6186a04ac43b01fa025426883d1079a288451985731492175c4fd848f87761d6430f432b87a20f34195443b812a28b21fec78707a20f341e785d70ea2223207ec58901f90f5624f95550f49077e25c85ae824f171c28585ec81fb03f42e58095024e0ce448c412781fa172c2f68503012a042451384d1144203f42e585ed09a628fc9d089bd0592049c52194ef02aa077c5164127812a4e844de85cb0b821854a718127071e26644ec8da9037a596405b8169007a0782093c39d0c2903f6084809509a20f2c1e780fd07fa10ec4b08a21144e1364052848d030a549ca94887110f221d41df80db10521fc440488e7137a049c51f86030aa6290a093c2c92d12049c1b5807f07aa06d221dc09514910ff61fe809509a225845108a3f0c06290c51685810a650ff6084809509a210ec5108919144e0ce426b85c907fa290a21dc09512c103f604a89610b86289a04ac095021218342c480950b8e10ec07e8625076e123c55389770a16073c49886130bda124c32d8aac8c1b189404a843b1592142c2e385f10f722b3c32d8a9e812b10ec3128095150a29f41db848f14e61624301865e887703f43128095087617243068a8512d60edc2478a730b120ce4320460d8d321344306810901fa15bc34184710876172400081cf0d1a251a34cc60d021215bc07e868309a211c421d85c9000218f40e789310d1b12ec11780f102fe09ccb9585ae8d07263431e89768c1b1624084443b8dae189404a87bd0876196c2558a8088771b5c3de84ab0c1903f6312809501fa10ec32fc65f150110ee04a80fd0d061894a7781550d1a466449284e505ba29bc0efc66b07960f342c0843b10d6) (q (ReplayFast.packedGroup 6 0x1d7c24881cf18122fa414d837289231d7c6ca865f1ae60dce2729232839b039c04d83d1039a4e0c1d785c90f1251541b9827b2b8a477cb61809d0b5e228c291972b28ea5a5a1e8c09b01ce0a24248912b0b921e2445184cf0ac61abc27b8471290203542d7863907a1133e9d085cf0b92133c0e78c0917ea2e9c26f88a3181a2f341c38be8899f4e842e785c91b2a35fc65284df114636646988d73070f1afc1c344918916039a239d68d2901110e2c0873b0f0507361df83d6826b1a1c26640d38032103a04dc0e705121a3409a8d930d060dcc073847b1a323794a778165075e54ec9c187890512504c2398ccf077e08d40e68c6b01a6356c0c7819105a2026c1a8838d0e5a110a239d41308f634646f294ef02ca1744a9d93830f120b140fe81e11ab602740c7819106a22374221c61d088504d634680e7051207540e88bdd026a039c6c485b31b321e1c1448d7f09ba11ca186c61d2a1e215c37a830c88e711ec67c9383014253bc0b2953b0ba21e2424593a1019e07f40f08c471a6213ac65283b1013a0e6417a824111ba133c248415788e203540ab41358d52215c0d383af0b9a13e4ac084712902035431c80f7026a11cc8ea468d81ce0a243648d931bee1a0ca7793832a7605946f28dfb0d6631ac1b98dd72d321a32184c81f07220ed412083090f9d031e06380128d93039c14481d503a236545ee86c927423292364cd8929de05946cc953b27061acc623969906e635fa359c0b703c91ac639781510a45197e6cc87531a61183632f860c8d4f37f43a98d5c81cf4e84073828905ae0b04652468da742333a341c1d5039e301a11ac3bf0c8208d232fc2d105aa3652306cc4705ba31b22e7c5cf194a0b7466845cf858a0b246ca40e781ce365c073865f18de0e4c2e782891bfe18346af83b329ee347417a8355078e211c40a85328cbf039c6cb85cf051200a4306c1cf1815173e07382891bf207546cb445b85ea4cb2145c58d08b5039e9d0828901ce073c07383970b9e154c3068553051253dc00a828b0052123c32f428b8b7a17046e640e78516173c6cc868317ba34c43a980e7024e15bc6c4873706b652f2073cd990512173c145868317ba34c43a9875f1afe029428180e70b1a36246b984d907ba41943f692a681cf173c14582891b3232943418bdd1afe140c0528d310ea61d7c1de85ed0be6362439b909311be4cfc3d886bd218e507c07d80f50fbe1a3435381211eee503cb7380e70e2a3e7a353d23320ca1c5434cc0e7281d1a366c48d73081e160426c96ef25dd1a0e6cc8ca529ee33e439c839d077a34c43a9835505ea205446788df0efe22642b785c1024e35fa145c5cf05120a2c3468397039e2e9c6048c0d0d7e44cc3418bf48d1b0a2c2e78289194a36546cc8bdd0d7e0e8c8998d7f0d071ef4255460d979a0d6430683c68cb70d64ac8428b8b9e53dc14487bd0d060bb432d855309560a2a341c5cf0053172c32083ab005206f400b81fc8517197c341848f051617046ec46838b26316a32fcc831a16538c616465ba9ee32946ca8cf90cb6311c39c8241117a046c27b86bb2461196ea7b85cb1b2a33e46bf839d2b4619ac4518d728c7b1ce439b8d108b9f4e8432d85cf0512073c6038ccf0c7a379424a8d192e2e356a31ecc6b29c618f232dc5cf03aa0a222a9c3b50aa519061d595888c7b00546eb4625a6ea43fa2e7c2891b2632940e88bdd0c4a311ca7185ce8c4b0a246c981d117ba364c24a8d3119f205f46cc4621816e168c0f2800902a5173e00a8d7e85370a6c60643cf979a0d4c5dd40158376173c00a81c7079e06fa11cc2392d6d187e5d382051799186e66a87532dd1183642495c917f90f461e8831c812b02543f745a187b2211a1b3c0db05510ac61028ffa83af19ac3c04117a2ca370207cc6bf0d1e137c16488d50dda0dac1b3934481970efc35683a504860b8c35381d72b7e045c065806301f20ac208ec11d1fed165e976956b253d16463f690a9268514b61ed852c861723843c2970327b6165c185455387663252239d3e1005501be037847288ef11dcb35454da7422e9a29ac2f522ed14ce9d08cd289d70b041668c1e891f1ce444b4299a39a082c8b54289968613ac590839105322dcc5bb8b3306a21d4c14488f311f220e4427889d2b2205d4acb8b0e8533123ca2a829889d7123c3c48b43053253dc570839516ee2ccc1db83590ea613ac5b9828911e623e441c884f052a564457c8b0f26ae0efc17995b085133e8414444eb85322ddc2478b330ea61d7c1d485c90c061ee4a2187a90be21eac5a88b672aaa2d741ee92c4891f2ddc5ba8299091e53dc5908b43072e0edc1af8b3305ea4e845878815108e0afc1e344d1877e08d611a81c902fe01ba25ac89b26a60a52247cb7515c22d0c5bb8b3306b20edc2e28b670e6e4e8458782bf089110ee054950a85330a245b88b771686074c570848f16ea0e5c21d8af904820ae414c8b2116665c5c5b34299a9a222ec050829916b910ee0e98ae108761256b2c935129a205b42d180b7001207241c0815303c9123e0e98ae116ee175423d8b2116ce15fca088753166510ee21d8b20887f42549ba93ba887705f45994405840a0d5c15f91b087fb17342b184710d5e16bc3959609211218e49da83d18022148a1e7c0b9001107de35585630b9a5a8423884f92c86) (ReplayFast.packedGroup 6 0xa5415493a12306303c1ca837519ad1ec63c3851b21160c3a1bac2bf11190aa69d087b0805f563c25d838302fe060c004802f01d10a4e41b88290d7e081401a829306ea036c15483448f630d8c16c829523060edc44b8395078e211c99f889d11263e843d8489d992e58d421d489797522f3c35f84df1f41224e1db916c852b0a5463982cb18e60e4c4464295a7420f0c1b18294911b358c1ac88ab2c7a37da21dd63d1ab50a56b1283b7052a10ec61082d311561ec6b1e8cce8877212440f8847267e0edc35f96350f62221cb1386930875221eb1e8c06901b1f0c4064881897603c40bf8183005e04ea43ac6bf058e493a3fcc7f91b3d1ff609581370ff90e6e1cd96d890e722143038d8a8ff31fe443988751c0a1a3c701487f857e211c9ee487986ca4a3243ac8750557090c17083bf055521d670283971c06170466d83b5058e2adc99448738ff25ad47028e0318ee0e5c2e082d31ace5b7c1ab932890e30d5c6b240138112004a14ac295078e0b1c610486f85d60b6492547f99c061fe49d0918318260e5466d8d6706b2196c42388372c7a359cb63810490db21ac9c5907c85e70bccaea486b82b6216a3fcc7f91c0521a6418868490c70d7c14a47f9a742218c1ca8cdb18ee02a434987f91acd218e6098cdb18ee17449c1935107261a4c0508d252a16207c424886186be564242fcc65187a216e39d881290a717449a8880da91a2034a8744598a021162422c24501d120fe62480a917bd20f61aa8f9a9057181c8cf907e904f19f498e45318a3614c2011c023233502061db808080f712ec078807b0ffa50fc4204815857e1e2a404c2cb06c60f1a1b5d65729090d9e1da848e86930d647d088f9109e23d441588f310721d4cac8836b06d25a241b38348900f51d429147f986b216662cc949489eb16ec27a4685909206222ccd54703110416262834a81f3170434780f9020a1662141c75306aa1a1417a828289bf23d441588f31072137a10cc0f10431133617884cc8fef1954a28460b8f0e146c30547f58b36211a342c39b28d904d63d493970c661ad434281348fe34a84975842f1f9d16b67b7827f0b591fbe3ab885a8fd7092400946f3874a1bca3f2c2b72d21149607885248fc30f7486f41c18382554a18ac37506291f769d08b0689d71ccc27547cf8d961c823dbd3a1173d0aae07782ab03891ed61ee8bda8f5f0e4c1c88c288f4f13846b7410787260e545c640ff81fe041a3d2cad7014e2e223d0c2e501e6141ca6942918772081414847618f12432c06a85af0ec203dc20496968f3f15fc15d478d86b60d2a3bfc5d504661eba3b6c20520351da612090808e570ef43c395b28dbb1b7405280a717091b76aa58ad28bbf177c57480a9160102b6056872a81fb004407e41fd82d607f2100c03b294d0706100810103810836a3a820c8c4f1ba436e4511875a1442220c44121a1040e31381028ecb0ee440a424f8f0a093a258c3b309611d8e39b8bda8ec30ea401887a88d731a3cb8146058b7216d45d145639a6e521461a45258a0e1ff2168c24105a10f4e0548af085ab0d649dd933903130e4c292417186b205a61cb8188827f00bc09f403d82d200f405d80b101ca181201ec16902e217d401e80e5037d0b461cf81ad05ea1ae20b8c3a702e206e215dc5d507a508061008ca905aa3062100c2c90576312a0dfc1cb0706158c0df41c185ba2bf41688c22809b0804026804903810836a16820c8e270eec389474b894a4c3208ec11d00091c4e1de8b048ceb0f2c33a4677adde0f222b5c74b0ad5101e20386768cc7539c3ef8f4c86ff00f4389411da366198a083c10706fe0474850475b8ede1dd49824407880e19542b5467f8c0219fa3a5c51d0eb908662018840815f02bc8a691b7043248da1bfc1072171044e1bf81131f5a08948e647358bfa224a370d22f0dba4bd437092fe8dbb1b7437392f68e631f7ca12856a8e5f1f7ca6c92e30412539ca8d472b802602dc04f47138b16114a388c439085a3ec2385cd2f1a5a0f7469546ff8b46568237cd5a7065d1bde20196148de758bcaf946f18cae15aa271c4e709c519b6121866c8ddf01149fe46eda60e49e436ac76b26111b26022804f03451ace3e8862f1ec51a36646835518fd1a1ea1c8cff0e6e33da341cb41169243fc58d460f8b4615a211cc5b70b662db2089c23906fd041e3078113020e419a307d03b246914c639b85308a3354540fd8519252118361db83bd2731173e05f851f08a2159a2b1c5a5013d031e28e944e816f02dc06345118d5621820c3c1870ace01c40d144ebaa1e215c35587c289bf1d4c32144cf89aa4f2a248d3bb0ea60d5484744778b16004c10f94fc829f13fc0a7418b82d259640f080bf031600f4056847686e70dcc32083ebaa4e0e04a94818501ea07940fe94e086e74e841b943d189fe0faa1b9d52901b60dcc0ea81d117ca2f145cf875327760d6c47988f5107220ac8bb837506610dcea9494d901b60dcc0e98ad315ae2ba41b182bf0ea64eec1ec88f3108e20e49ee836922ed0dcea9480db2a4e0ec41c1818516562c1c5a5875327760d6c10285d50fa623cc47a8b1b107220ac06e917706ea0a3c15a82c3168e0784b3781f300560bfe28891428297052c17f8857039b1804307409b81360a240e680e707a21724a2a93a1099e228c30682ed09ee)))) (q (q (ReplayFast.packedGroup 6 0xb9403182e7288e0d742cc884911c243fc66341e98f0a52dc18381e88533090467d83b52d9e33ac0c4820529d107a6a1d825a83c70ed41f38c6480bb017417282e7056a018c0f18c2f05e631220f1c2e505ce018c0f496cf03c507a603182b505ce0b940f4835d0732166442488e1068e0ed44238837105207bc240852d1a96377c10282f511261cac14883450532375c74f86bd02ea1c64331452d8732018c0f4835d0b322124470948501811206031834f03c607a424082f398420ed41794481869e018c0f181e9288e166442488e1068e0ed40319447069e03041f381691b9d030603180c11c090d1e66c948519790bce63a859318b907a662481ef189207a46c0428185020abe15787110fe10abe2138433086a3ed2154cfcf2e8210847df42818d3a3f32027c04f07e107a66538d9d04821d120f1cd23185e3434642816919f5070ead5928c81e703cc0e182ae80c7018c24986b881df54a406e80e481db00242d181c9038e0e0407580e503d2054a031c0630d72078c17983a92d261d0439f86a90a1e1ccc63b847b172606b46328c49076e16fc18c80ed18d5018e17986b90752078cb49873f0e821ccc354850f2b0a0a040778bdf1b1606b42df80630c1a0c6415440efac7a1ae40f1850f05e60ea4b4987410e7e018c1408347076e1ae417983a903c65a4c39986a90a1e14b4240406385ca03bc1df81c500c60504a9a85eb811a0022240c1ad198e1204667452d87260ae42968d530d423792296c1ad05e6078c35c86a92cbe0edc1d496930e66143c2df83191ab60d64342434785e60ea414083b703c6561435c96930e660c045ff83472bf6301c85b919a85031ae417983a903c65a4c3998df11b3e5b7c6b383590a5a211c42588290faa5bd46fd96032a52336c06d82808a5b367cb6f84df87262022076c0dd0a1e5a8407b80ed016912062df83198bae15d428d919b0c1623c423788830a5a590a140c24105721f5c14741e38632078c6c5963d278e364c2ba86b90ebe34cc6cf8753050210ee283820506b60c2625d96332396065c8f441e383c61fd4403835906124e8465e430987260ae4449963d1bad0bce1798c2f18920c64a788b9318ee31940ad907b0612308218ccc4903c63172179c2f32e2233ec1c996cf057217d469242f3ad9e0f0c1cc82f31b162f7c699873b02b606b417a8319073620bc6c9952720f6367c1d88ca70f0e090425342f3ad9e0f0c21d84812dbe137c17982f50bd6331cb0181c50c8e37922f5c39910d620c4424880885e70bcc64b44dfa0f6336a240d6cf0d722ea417280ef06ca1d342f5443b87325b3c24087cf087512061e196cf09be06b412096df07321ae46b38df10fea0bd4436886b0d52143c050882f0902129c1b2917903de3a1a26fc4df1825201e69981e31a951fd66cf81e31bbd1f3e1cc87f503111f2e28387ce8e9b1d343e5813a8d734e8435c805c8ff70e7ca6b47f9857a531a3ebccdb040a359a3b2c0f109f608322b2c0f109f61594106c26d041a1d1a308c3a90c211ae62e6878908e203c427d963d097609b42d7817f100d1a5699f82d30da222721bac6d106e916661e393dd2b810e6e30387d70735075e2bd81d68abb0e4c2cc404d875e1744a4c804c89270b9c1ecc02f011a2202182c82f10d50bde3a8908f2c81078e9d081e285e70e4cb0182cb1156356a14ac1a10aba06aa0f1c1e3184258f464b835919b60e4c66782cb1155078e18282f3052a078c61e839506b20afc455886e83c70c14179829509260d8c35c8539057202a412083950ea606244238849106e1d9401a881f03c60be417b86c30d82542c34a80950ff60f64a2c834a8d735b1c342c189108e20dc08245f5915658f468c4493872a0d8c21dc2b9115610ea14ac29505e6124c26fc2b9072657ec4558886892711ecb6782b9072622ac2498d18868f2f3c23d8cea85e7349463b847b182602a42e18d67040a0d641d4824105720e4c1da8189108e21244258829106e200440f87d5051e06d412c80db02aa07b4a948dfb2d8e37c4b7a82f3068d0c161828c77187a0d4417a83910eca21fa184cc3d06a20bd41c88765105e217a182c3b50572090418485c301520c146b380a910da37c2184c30905720e441af85290312211c2cd843a8613304c6b385d1075e06f41a88df102aa21a442d43058f0e0c1434282b9072a06b4400830903690a565c9847b185d017614a8ddb1b02137c6ee839700ba0aac65e82c70be901766c08ddb1bba0e5c62e82d300ba580c6ef8dd70d42352a02ecddb2d6a1adc65e8ddf0f821afc99394751a9658f46eb8f6b00b91a3e1cb83510616543226fc2951b02376c26f82ab230632f45fb82c7072a17d66ef8d4b2c7a1a846eb44df9bb6377c9d08c5d05a60e4c65e82410d7e352c01a8375908e196a14ac7f9052a0dd46cd8d9d09be532c46f933f111a577c65396031b26421469944df873a0e8c1d08cfb17be56546244375a7421fe414a84df1c02335c1cb837489bf1fe41db829509be02b416c85f5072e170434786b92652237c99f8357113917d616c8c11072a0306b1e88711aca224c6fc40ad9fd20eac32080c10b4a06e40b280e50bea060c05644df852a137a437d63d18d5137e3e086b72d6a21ba14ac7f9052a4e84653888d1b360b0c35f938909be34ca446c5d7055358f46c942958ff2) (q (ReplayFast.packedGroup 6 0x7a63ab8b3a80ab07a42dc85d905aa08945a58b470d7e118c47888e100aa0dcc04d87510af21dfc26d8b3f04062d248498b4080ab2d2c5a3846311e223841de85d903822bc409a8055167e2d2410685cd0c210b560f485b9044a2d2c2ea82d506e6026c3a885792c8223dc43b85e109a61d7c595963306b608148e591fb23d2067c01542d5844a2d2c2ea81e90b720b5404d87510af2590447b88770bc2134c3af8b2b05d259b4b1987e285ab2bc412083bd2a52036c59593bb2cda52b447a422d906e20a4160835b0c8608b4198422583a207a616a8ad917ca07a45ec84dd0b6a2f1415d857f17b507a616a85d903d20dcc1018be517ba590447b88770ea215e42ea85d917c61efc2db85e109a658cc5e2875f0df907a65f28ad90bb22e2c1798be30b9a07a4112861085e70e845ed843f17890b5623d88bb05aa2d2c6d28d871b221374a71836d189e0dcc07342d5877a1254131c5d508f622ecb8485d90f7e5344179809b2e5e1d7c16a87510bc21ecc47888e104c604840888ff328b64312179d4d111765b0ca9483eb28b60124174966d04120c6a112c22517c10b5644f88a1267e238484285631a59089634584e2841b1a2c0e085d5168e2bc435f82412512199c26980db0419057e0aa858e827f1d5c6b6413b8d7a0342082c105027e04ec0e980fd173504fe09f81050276074c16a963d02be03f42da8bc3177e08945dd42d5847204ea112c5790ea20bca0c0c359030104fe082813f027507962bc87510efd04fe0e9813e82bf2edc07ec0f12b1e12ec1bc817f0306057c07e81bf03c904fe11280f12c7a12ec283817f03060f8409f8bc317762ec45c3839301810896078963d0976141c0bf818301d204fc0af944917862eec0608bb081d3563c1c184bb2b2603a42f541358baa1afc34994ce820b04ec082823903a603b43028ba3173a0d640768b9d175e17549dd875311e623dc3ea8877026a2e9c3af857905761e0426984db09aa2eac5d0809100560c241128ff2826b03b4127858b174a133c5d041058276176407681050f86074c09a8bd506b258f4606875f0af21d5c98a864f251d04d609a83a501e2563c0178383011a02f40f9959308b25cf424f827c826b03b408281d30bb258f414c88f710ee23cc9c785d50f8603c4ac7823909760de41818175060e0bf42f084d3026a21041fb85511812136c5fa410581da074c0828bd52c7a30343ab85790ebe0d642838205061104160e980ed2c7a0b542498104860f15e42bf8bfc820b2e445c496410ea20d64479883902090b561c982d5102a2f32181d73b060620545c84303876a0b545e68bc900462f4a179c6bf09b61dfa167c39305725a4214cc46307fe4214604428f8ade093a136c5cd02ae5a4a12dc3a52b1e00bc1c08f7a847358f407884bb02fe060c11c40eda6a2534405d80b101d9093e077816f01de061404681a2847313ec3a380b504da1164a1f413b827608e40ea8b02847304ec0ea823908f6074c569423983aa04ec58a8b17072e2c3421f8b048407173435781f70c2104ee0ea813b040608e42458b2915da0b5458c423983a62b52101c13b03aa074c56a8b27002a2c7458c835902d22bb41b980e7163e06063ab87048277075409d85d908f606041b9809b0406074c5728ad7058e1d5c3e1875f05de4952101c3730136174c23d9301076a1aac0fb875f0406074c56b8ae915be2b741ac875905760bdc003873308fa17e4305802b1dc2067c791418188f60602101d7310ade0ea40c296f109fe114c20186f707a2168c10141e98b9a0ea43d596a12d2600ac0ab8171807e50ca09dc13b03aa1254b3e81e902e20ae457b8aef087e2c020b8c8bb03d259f411c83b5049e039c12d8b01167605c45b2425b810222ac1ac8b30849f53440b688bb074e54a41f59527030a516c024838103420cdc1a78733089107a657f8b3905aa2e0a0d7c2d515ad04ee0ea813b072e074c56b818106e6039c15f81ae83c71efcb6041af86b222ac574418183a62b5c56882d515d104ee0e98ae681af1d64842901326bd030615f86a080bb143c06286ad1022186202bc1410276143c06b403581e2017402b82e1006a018c3e084fb0e8e1d940c0826d0fbe1c940ec942d27c20b7a02bc05719f6312401a80631b360b3c6ce4057806a017402b82e1018a13ec078856508b258f403d4057a74200d402b8c2f00ba112c64280631a460e5c6908bbd1136237c34a8d2480af015c1c882b50181015e1b1805705c200d4ae582e1035e0e4415a83e705c20ad41e38847198e37c41498d52835f0ad40f14057a74200d402e82b5035e0d446b18c3d08960f041a883912e0e015c0d68bce835f112c03181af18422e4c1da93a9091d06be1c881e303d20ed49ee81af109107a65d495cb0969078e66b83b507ce37b202bc2410d221e1402b41af8d220904185405783d20c0c12787f8806b0b9c02b8c2f05ca321412080632892349467d805d056a5b3c67582990b32036c42387f30069015e1728057194e34cc6cf888d0fa5015e17282e7056a018c02b8c7518420d740f1405780c60b9ca2382b50182018c173944705ca017428786d708f20ad4080835d03de16644238849109a20a440f88e1103643fc17983b504821f9412d80a10d160e246f884ef10f61fa46a9824103de0814395828f047606bc02b42f3856a) (ReplayFast.packedGroup 6 0x4e84015806105a20c7c87f832d11ca13743ea81af1a9d0c7e2e98de31ada13740d793d929350b462b88b8307c22cea030c0d7059e0bf4101809b274215c43c494ef0ba254ec9c1827b075e0594ae2809d03c22d2c0c8818d11ba018430e82ec84070b3c06b93a10056080c16881d5162e0c7cb8b8b3a840700aca77938302aa02840ea820285fb005406b420396022c5c1018b3a85a307545c142cf81fa035a101c24105720e441a888690312204c4248733103e586c42b41af8e7610fa0a7c3b5076e2eba09acbe5210a2f1206bc0d7026a0d740e881d3168104d606b814f026a074c0e8830b06322bc458d8b3f0f0e4e845838b2b0c1a0b4209ac0d7029e0bf40d793a1026a0c6456c8bd917162e7c04d85d509ba29c410182412a5206145e280db0cce1af415d856f0afa5d1427f86f6826b06bc06b814f05fa15c418c8ad917b2137409a41af81ae075418c8ad1274206bc56940d781ae0b3c0e983272c7a3622193c2cf03a6035c6c881ad061633dc9d08ca31a5e0db4b2342cf81ae3014b1e8bfd17b60c2c5dc8b8f07324e845d28bcb05720a661a8889281af053c17e829903a60c2c06b82cf0f0e0c9c9d0958f2c7a0ec46bf8c47194a0b4469843278056580c67c42cf81ae0aceb1e8d9881af06b42e985710a360b3c3c3830902b612ec0ba80d71a5a30d483f87ff1006200444a888511420acc2f042cf8616361c627882b1a010a863a8875717a90a669d0814f06120bf414c958f2c7a12ec1d88bdd17222f345d3817506a20bd40c48847106e187c1a242998612174c2b880f12b1e12ec1d8817505420a6440e889f0bc2134c07480a101ae2e245ce8bc503de0b3a14cc539267e222484286d906f62e7435e83f7064e0a62150cb9917aa2f945d7835103124d34423414f829e16cc11c83472601053e19881d303a208e41e08b410bb615bc0e981d1035a0c2c2b8857d0512549cb018b2b07620c645788b1b2e8a2c1c17a872b073e0a84478814f168d0f0619881d303a208e45a083c1066208e421d81d303a206b418583190d062bc458d8f8116921e1c46f815b00ce146c04d9603165618343b48b068877074c0e8830b0b9a1aa418c8af116364e8458383bd08761b6435e84f92d425204b469518887706b4478872b22c10f0619881d303a208e45a0833103a6074411c830b07820c643418b470baa237c99f843a878308e419881d303a206b4185831915e22c6c5a385d5073e0f0404d960316561b1458343c18baa0c2c58d85cd0a360f0421dd3890fb90cc611c833106bb0d1c56f433184720c641ae809b087615fca9383790616114c198846f02fa112a237d6930e66124221dc23906ba026cb01830b08a6176417681c108761f04225873d2a0110ee238952706f20c2c2ec85cd0f861ea49cb863321950d7611c8319087608e41ae445395aa07545d9444b97c60754573435d866242143ac88f111e623849c787d526be05d49d0802b21fe112c5d6835d17c5112e0e483792d261ccc21fc3552de910ee28d85710a720c642ea85d927420bb40e081350662134c842875911e64e3c2a583f723aa51d47b587c324a90f861aa87ee8783056c47888f71002220ca9b887720fa14bc23785e101420f6c26984ac87130bd41c443a78e760e6e1aa82f686bb23c447c88e1109e43fc1ae8bd306a206221c4c35507350db6622872b1a5d0d765cb81d318990d1e0e881d517b504d62e98135066345840e981d515ad0c6618c8ae903a62d2a18cc1d103aa2f92185c30106134e84015430795de2ce40118b2e841f083cba7420182064e74100427fa22a48f42a1925484e31b3c3d0424b9ede16b413f824b04e10c0e20f92d285f70efcb5442d58fd659da131c5d111ba215a119c56b0acd004e04680128007000c0d4420d84820adca55410589f25202075c4db0f4d015623782fa8057041402a80eb005631fa09ac233210900ae0768b9f191a16e40158cad0baa4eecb1e88f7194a21dc2bc85e104c6124c654402b991a306465693bb11e223840158cab290a04d2015cc8d01da2e7c2dc8cad2c7a32942bc82bb09a61d7c16a93bb11e220043a9860d18320e7c0d683a9041a328405484d5036a327cac784bb01d205540488381005600b40cb9314841b0ea4656820d19450b566468cad277623dc43b85d51952328ca4d826389b604d611c8ca081d701540828c7f160e04d424a80ea826b32b458381d1173e183413140eb83a22e7a02ac0eb05aa01540828cfd1a02118c2ea88f710ee04d461380ad176616e41818cf509b658f4078802f0bc233e405e857708b233ca181c23905a904d61de8135047233d2075c2d509260c0a02bc017001a0224075805686070b5402a81051a02309c07e8bb30b720e7c11c8cf5015258f467c87512c8223c440081b502aa338c3af8365119a117216ac2d500aa041458d42d580aa041468082d519ea16d426e8cf70f3e338a16ac01503a22eca12dc35b26490156082805501da176416a8be51a7216e4b1e84bb047254b43af8d991b0e15e43ab83030f86368c98a84db032e178412d88a1189e207c3fd43039a7258f46cc875708750bce2bc974685ab58f425d8175044a0ef42ea87b311e620e49c782d526be1e3469742d58f1a34c2112c7510cbd083635496930e660c62101c3bd17c22e2c5ec8135857a04d202ac10500a9))) (q (ReplayFast.packedGroup 6 0x331c0138ca680eb00540458075058a14a404581d1039a079429c875f1ada378c3ab83010a12140c6e584d90d76035c6fa41e58116074403a81cd0052005416285291c0e31ec6f1835f0d26029c2ae41cd802a53bc0b2830101724e0c1d787890b9614e4014827b2b8a071c04e85af04c60734291407583a2172c18080750172369469b8355249215bc34382f68173172c9c1953b0f7244ac29b950f092e523203ac1d1056614e43af808b0602097ca7793832a7607940b280b9019a0324155804d05da070403a806b22aa46f410b8f9e84bf1ef435d86872661079629c875f056653bc01482ed038209ec0eac1c7213e06340858f9e83a700546c041d1811607440158391060214e411a96cf0c2e211c425933f0faa074c2eb93f283a700ac1fd8df083a300ac18081d11c0a56ac0e98dee83a3005401594ef02aa5a140158d9f1b1613d46c0408b81162c5c586826d160d022e0ea85cb05e6022c0f283af29de074489586032b86097a0f2cb830bae0792045c2f303aa00a40f485390ebe070417692550f7a14a404542f396562d2c5a0873b0aea0e6a0eac02b16fa175c0ea8b4484db175c01341e98ea207a211ac02b2d9107965c1802716d90756015802716d1022e5c08b6f29de05940aa835f068a1cec2ba88491096220c3ea84ed07161e0c2dd83db0cd219ac5b284f716b2022c2c6846c83a715d41b082f683a31ee40d341bfa47606749054135994213d465140eb80560dc45a2406189d60bda015d3a1037e00ac09a81d501d601841b982890ba6074c186802715bd06fe0758314826b0c249d0806101d604d40e88b0703620c641b982892c8223c44418607168104d69d080eb037e0c343c7806106e6039c0158bdb0c4a04d20dfc30d17c6018411a81bf03ca0c34080826d04922f62136c1bf020201841b9809b04da0c342ea85b509ba178444f933f026908d60df810106e65cc20f2c1e5061a2f8a0f2c30d17c2018411a81e50f6d08d62da831717b107960df826d0d7e040403083730136139c0f241bf84da0d4c18f81bf046a01820dfc0eb05e606fc14442f381d600aca7781551656421447882f311062d047d384ec86a703ac56c431f81d62d2218ac30d063109b61368101062a0c62136c0eb169509260fb8249286209b218bc5d90a790c566d2848b00c10c3600b806085e7033403041fd8eae517c44781ae837f0dcc03041b9813a237200bc1b902ca07f40df8017016d06e632080cf07020eac0dc8621037906fe0b5816503fa02fc0df42a1ae32310a101d52907d6061410141578b9a09240ab429b85420a6a15dc3530a690ace3a887571a710aae00481c681a31c0c068414b8c1a32b41dc8d3881d701840758501017b00bc05e80e881d7018415582b3029603ac0e98d7a81d70c5c15982bb0baa0acc0a585b903a6327c23188f710ee08e4075963d05e6178215dc14b03a635da159c06105560acc18b82ba85670c5c0a585b900c2074c6d183151a720c3415942bb8b0617540a585b903620c7c0e982bb1a6a14546464317892601820a5c0610926052a15dc4d50b6a160c15d42938a3e0dfa0a5c061062a0aac056963d05262f845cf8be5178a2f7435f82f502950a4e030802f011a03c405e813d09a611641ec82b52b1e0ec4b1e80ad062a0df41498c151812038c1ff429380c20c541c88301015a0aac18b85b5071a30345e68ba7079e0a641498846871b174c1c685770bc222a4427801c862f0184056831517ea0c5c5fd908517910e365e38bf117420b1c071437d80c211e4066831e804f15d4013437b86be1f3a1b7c5bd0a610db62de934885330e4414c420d877208321aec5d729f10abe2b782ae868f1414412434587222182198c02b190902ce0598844865b113c1ea43278f120ff218fc31f03a608e46c38061062a03c40e3963d1a5a05d43e38d7e863f018418a823917b22fe41558ba3062e118c5fd431780c20aac5d182c7072223e4427829917910c56155802a84d709ac002430d8b0613842e993f102f9020e1cc8ccb0106355a185c7a517910c1e18396dd04aa4052183d19706fa48e2001c00303550bf639d96e4845708ac1148fce84b30c5412c42d1862e0dbc26f42cf87ea0a661d988d6849313e48c041d7a7422b4a0ddc5df16c905f61aa875703ad052e1a986d281c70e4414c40d78e764c12030c06105fa4e8407180d7059e05f40a581bb2d6200ac124809b030a0fac0b5869b007e06840ea834f1b1e3e6c69741bb80c24e8407182cf037605f60158b6f16da05f4598424980c20bf49d080e3029606ec015830b0492311461c9447058a0a62124c1d51afa538c6c741bb83aa328a0a5cdf518d23754a718ccc80df01bc1df878929de17441d781652b8a09241c6872d061a052a030c2cf01ae0c2c03082fd2742038c0dd809b030a0fac0b5869b007e0d940d04203802205ac195869a837700ac2b881bb0406137416890ff11be4cfc842964119210b4666083a71a99080e2b885d50b661784196889f267e4214b208c9a83771c4c18381b7a10a23cc3ea81ae81c7035c16782fd04f654a49c183af0ba2571404e94ef02ca54ec3c4830b0bb2078446e8263036e2034a8786f50e1a038a037c1bb2b2e05fc037800880c30b3c06b82fd04060184a9496031b0e2d2c6278cad04f6538c6d2406185fa0b3c04d85d30ae2) (q (ReplayFast.packedGroup 6 0xedc2eb85292336009c479883920f630745c781d118710b3e6628cd308b632520d3c02b00c60a0c0d342c5858a33a2166cce91a360b160ed8c8282fb0e4414c80671bd630346b08cd502b61cec16382ce80cf05f45ea8baf180a0b1c033417d82fa0d14157cc9d071233320bec8491096220c3ea86071ab205f46dc42999bfa35ac6f9838918290a0e28280bc841f0e446ae8c0919a2379c0ae830483a306b414141cd876e34f40ed8cb2834f069c6168c33076e466c479938f185606fe262835c834f057c0d38c71173230fc1c48c68834f41ec0d383b718da30ec0ed8c1e834f175c294802718ce0b1c60e415f8056515403140c98046026ca9481cd2a4d009600b8023013600842c485cb0bde0094a9495270f7a0de409395c2818f031c06440258042008c04d858902120092064c74b094a4a0c3b8931e818f1ccc45284a5261e1ddc9424025802e008401293832d8654ec2848092809b530c62b40258046026c0108589013900860268021018e0094015815e818f008c04d94ef0336063416883cb018e1c1c14c8856818f0f2c20382ae804300ac02680170046026c01080250d7656acb0181e503a206fc7f8802b2b561aec090811f260e1c5c075409d830a01be1b281a8804b1efc010c04d002e008c04d85d127060f2c01080252a1e54ac2ff809d0ce90096026802510ae1c1c3e14025809a0084a9583cb0cf5008602683cb075e1744011809b0b160084a87952b0bfe0092010c0230136162c02683cb0f861c1c33888c710ae008428e8729289d01361b2806f009a08540e1406f8f7e0136011809b0ba20ebca77804d033a063c037950f291a54ac2ff8633059901bea77804d031e06749c18165075e008c04d87c300de5a4c064952b2a5201dc119406f802e008c04d827b2a510136a77802301360134a87948d0c6601bc0cd818d053101be011809b002e0134a87948d0c6617fc17993830ba201bc04ec1a70bf609ec04e876080df00ac1e6885306e253b4162404d80560bcc1e694ef02ca005c0269383075e008c04d806f2a5206140f287c32d9e09ec354969301925b5c035807704be1c641074025804a031c3a442f38046026c2c594ef27060bcc9c194ef02ca54ec011809b08ee0264a9442f38332100c235832508d10b461e5950f075e1744011809b2a5617fc166c0252a3a432a162c40b16a50abe33a937b0de10a0614082af058a1fc421592aa858b10dc33941c380561aec0e142998e921474394856884c700ac62481ef19f507960f2802b2b9d097e8a28f8f0462480a11fc02b18920b345a2421580565b3a0f2c02b168a2bec15c8b1083ab00ac6ba8b53058a32d20dfc02b16462c445a28b7b166a5c5c5b441af96362d245a0836d1655057eb6795ab0d7621e2075c02b2b5d02e66d08c4d0d263612045c58d0429019e0d788d9053101861af81ef05a1008e9d0802280531f14075402380ce0184a7b802318fe322c0148c8901023202014c02300c253dc0338c7f160602e464382dd005206fa011c06129ee019c0af878f00460e5c04582c502970e5c066808111560d6467340cd9a2e0604678402382be019c03085cb29ee052c680919b019a23c461388e10b3e008a0afc15f00ce01840f282c529ee08fc0df8d2919de512435041bf8a720184033875f29ee53bc05c953b02ca0bb40df8751017e07520dfcd1719e215d43ab8359037d08fe014806083cb0ed4a7b8b2716522c6405c8b2503b70b1c1a4415f80c2019ca7b8d0119fe338ca7780b92a76059467b8cfd1f4223cc9c7848d06b9022e03094f700ce2ca458c808b06b22bb415c8892819b0eac0de815f19ed022e03094f700ce2c9c2e583ab019a06f458e93f7163e05542e087950aea4f9c1b74075acae1e52030c02b00ce0184198847b19b2331c64b8181194d018629c875f046a01843c787bf00ea076c045407580562d1403a8b6881af52bc22e4061805614e4033875f046a035c030847b16f61efc0edc2c524aa005c17440618056035c5918ceb1a4a348cb6782c51126344c1c9857500c230ba0e9c02b16d104d60158d8a81af00ac6ce847b19f501d601581811669019e09a806701ae172c03a878f03a6506ca8285ee83a715bc6668ca31926175c39c835f047d04d603a873d002e0c042de806721fe23943ea8135218659b42474135991a1a34b7a406780ea019c0e98015076a04d416285290b2637520e9c07500ce005c06b80150a120c043c786bb0b7a1cf42e590ff11ca22140e892490ade074c16282b92e360bf457941d38b7a0d9a0e8c7bd05da0704929406780ea052c00b8067004700546c88c45004635f2033c0d70a7201d4159875f002e146c03341cd86f2570a033c02b06021e3c35d873d0362076c4059395073a0054284859125821c2c03392510382140c98290ff024a237c5a5815d86aa166a033c73d0b960bb421e944b0a0615bc3878715260a019c003931f02ba4f3a09acb5b16622dbc2e083511f35035e01580750f1e0c0429c87bf0ebe08d4b678365251d022e0158d9f002e0ef4624802303a501d603a808b195633842eb80271995022e06b807501160c041eb94ef01720ec40aa8135039a14a42eb82dd004e33220e6c391199a337c64e873b05ba0b3a09ac301194632b4646868d19521cec2eb85950cd604d41458c9e81af00ac03a8cdb0bae) (ReplayFast.packedGroup 6 0x23340b6875f02df0374a949527052a02fc1c096b882db11740b3c75302f9035e017816702de05b49d081eb03c254a40c7819101361d7c11a82e1055e035c14c42e183a6123c237857506b249fa098c3cd060a1014221402f87b200acaca82e105ce08e425d802f017a52bc0b7813086a75bbca2b428d86ce081421f41378c4e1b8437186eb262d04c603187c5056a134c09b8501026219f400f907121e247c486081b309260e441a9837f06da0e5c14688d489870e5c994445b885a2144448845a806b33f401a8bbf01fa009201ac0351a36073cb1e8b24806b06c429c805d039e2c92015c02b0069018e0158062895b00ac41f44a580561772232c02b08c9007e015801e894700acb5a449780565b7a24ac02b2ce5124e015960e892300acae5448f80562cd2246c02b1621122e0158c20890300ac66c447d80562de223bc02b1c0111d60158c1088df00ac5a2446380562d7a22dc02b0b09114e0158c96889f00ac5e7444b8056352a221c02b1a7d10fe0158d32887b00ac6b2443b805636ca205c02b1b9d101e0158d52880700ac66343fd805637ba1fdc02b1be10fd60158dba87d700ac60343e78056364a1f0c02b1bed0f5e0158df883bb00ac0ee43d5805636721e7c02b1b010f360158d74879700ac59143c180562bea1d7c02b18e90eae0158c5c874f00ac624439f805631ca1cec02b18c90e6e0158b92872300ac5ef438d8056304a1c5c02b17d50dfe0158bf686fb00ac5ff437780562b8a1b9c02b09dd0dc60158b7a86df00ac65e436d80562ea21b3c02b194d0d860158dda86a700ac6074349805637b21a2c02b1ac50cc60158dc4864b00ac6cf431f8056380a18cc02b1c090c5e0158b7c862b00ac6e3430d80562d4a184c02b1a090c160158cb485fb00ac62941a99f0a06a217bc67f26f508ce11986cb2c290b3e04c81292dcd0b362e593510049004e0158d9d00260b3c2c48d9684331d4c33597128173141403d82f6802700ac6ce8505005608646ce8013016701ec2f64013805636748b4802b043235e46ce93b31b0a363c1ee82fd0bda169416685810172519c65580b30026037434386bb255d02ce38787030ffa0362009c8252426004c05982b718990b360158d9d05fa08646bc93b31b0a363c1ee82cd17c6368426b82d18b020b4217ec02b0a0a367217bc7bd0be1086617b8219059e365a10cc02b1b3a144c10c42f78056228c6ce42f38dae135c34986b725450b3601594c91b3902e60158d9d0b8e1f9c1ed85cb17c6361420883ed07de1fb48a5956b0bfa003402282f3189a02e4054851720d23d3c21b82cc85e70bcc13c40b9805636742e58be30b8e361462680b9015241aa179c2e1274a3db2168d29f059a42a40d990e8859f36946c785750a3634dc3ab85d7059e23cc9c784c50a9d0b3e8428d36859b4a7c3f6905c85870b0c15f8b46858b1b74585416386f2058a157c02b194e073c5d4429980562f3c0e78d32841f00ac2ce41d180e2103a0e6c02b09450716015837682fb00ac421414ba40647f420b91fe81d7130c32440cd805601745ef8d93005633ec0318d9d26da21cc4724067805631ac610963518ed0176015805d00ce03340318d19180e37e41af936d11be23ac41b884f0312333c0e28d5b046a5c32066c06700ba41ec06680eb0b92184c416814b02fa019c83d805d019a03ac309814b06be17244168553067215bc1078863039a212c33587d508861e043a98d508297154c1668d1e81d741ec075835f035a154c1c982cf057209040c4884702960574b7987851bfd052e6af83e71aa103ae83d855319d2320c68e83590572171431e8448819b30345dd8bcd06f62e9a033c02b004e018c02e87bf005600d403182cb01d5009e83d805d019a009c36b82d30a52019c041c5130b1a19344164027a0f6430c0a580270a520a6430982f30b8a123a013d07b21860ae415781ad20f6175c01396d51992184c041414ba0f6052c15c8529182a0b143098c1682972ebc1368ba4819b41ec02e8393019a0b4c0a5823921860e4c0e88cf11916343c32d95470ff507461698393233622ac4788359103e31f43fd8ce482972f0c3508bb0819b41ec1c981d10c260b44066814b01020ae464041d1872633b464381d11a4d0b466448d2919de074615c86a0834f2e3c0c08b8880bb074402e81a705a237fc606936d11ca20cc6b0886b1bd50b4616881d100ba069c60b82f39ada0e246fa42d183a20174162936d11ca221430388eb109e237c0d6878520f620dc1af8391199a356486193dd0eae11d2162cc0503022f520e8c05d034e34a402e8d1f019a01760d3805d03a20edc16282d120f6357c0ed8cd285a30b141af83b705a2171424782c720f60b3a168c2d111d6213c1a2854c85a343fc5fe42c586be0e441db87510a52466c16388f111e623843ea82c50bae009c83d8cca858b1ce43c986e70ef9074601582d1034e01741db81d120f60b120e8c6d70f7a0744179828318610bce1db919b11e223840408445067a34220e8cbc101022ee202ec1a703a20bcc015803500ba0f64635405d80560edc2eb919b004e23c4470805d2daa37ba02ec02b172600ac6088c0f11320174a7d42f380560b4601a83d9185d07460d381d105a20a0c61642d1850630c40408c2a83a3069c141835f03a22e4463785c520f630ec7cd82ce83a3))))) (q (q (q (ReplayFast.packedGroup 6 0x4e8401780630dae019c11c84a286eb00bc9d0801f052e0d841ba839b089e0d241c6439b81da0a5a1bac30101da03e21b0c29727420d84076836c86c34e84017848b0566125c25a835908a50ce619c8297847200bc03186d72742007c25186b70056018c325416384ea0a5c0b143398036162c12742b3a742018c18c80630566120419c86d70d7e1f0492794752c7a10f41eb8f6b0eb249521a4c39306e90ce614186d70935019e033913b01fd0cce181841d1fb10c0e15482f30866106c7e142f3886e10d418142a985525d0421c84232591091e2d185ec83f7091c936405f85e614640fd805e861f118480b43098c925caa182d58b17e50bf66e68d470eb2375217bc5bd0c510b461ee82d085070a0c01742f38a320bcc21584131f850bce7da841f25290b9e0138dbc827304e411785ec83fb16942f841bf80ba1a1a074d43f0e4d01ee3079150806b0d846c1807b058e0b3401a407bac7a360c6ec80271b060b1c0118035839e2fe2013c027006a30041ca907b199220546f9402785e612c40138083037e3722013c41100020bcc01a8539004e12ec282958f04720a0c0fe80e900f60e041bc819705cd09a6134919a837f466c479938f037d00d601a82f380c60bcc1a4403583624664a7b803505ee319c83d83ff19920dec6f942f7878606c4a7b8035233241ec1ff818118f233741bd8e0685e711dc040831e85c3018c23b42c7858e0b4c0118ae485a70b1c5c085d7168e0edc5b583950ea2466c479938f28be05d40e483bf102a2c4a163c28908fa0b1c5bf85c916d61e242c481852a520424abc85cf0f922d845aa86c905ee16041ee866f25550b1e1638b4708fa2dac59b818105120614a9485890be617bc2d187cc858f1e3c3de42bd8b92103200fc01f074e0b1c24542b387aa0b1c240401f857a0b4c1b3401b8dae006c00f422f832a06e609681c68173012ca4e401f80c600bc11c87c109461adc00f8826803758f411c8283045e41ec36b85052b1e03c425d81fd01fa03a403d838106f20e140c88197032a17c40dc83470172006c3d6807d286a1f6a00dd52b0bfe103c00d4225844a0acc6cc40adac7a013405680bd05c20ed425d817505e634f48cd87510bae23cc9c7945f1a750bce05682e1009a0a5405e42e7832206e2026c0ad050608e462b8d4505c202b405e86d7009a0bcc5f882fd0f7a4e0c05082e685fb52c405642f39b5e351417080ad017a02a4173c3590ab90b860568d2b017a35ec35f84bb030a35cc18788f1103e03f4141823917ae31043fd8d6e854f17cc32285ec83fb141405940ad815a4e8418240ad80c60cc422183b903fa0e2c1e682c7015a0bf412086910d1e03b418440ad83fa02b41c541fd80c60cc41d18443079a0b1c01782fd1136237c368831482d708bc2e582a702d6185205ed07b0dae0b84282958f097608e4b1e80bd01d203f41c08379070a05d4173808300f60ce40c881970372017463f8c8d194a175c0fe41b9ae9206e419942e781fa141405e963d04720b8483d86d7195a330c66a8c2500ba0b9c0418cb885cf1a4cac783790702141407480bd2c7a08e425d841109ae15cc1ee807b0fda165c8af82f3254606440cb961085c341ec17082e7199a324c3a98505097608e4b1e807b0672328c65d875f032e0d6426b927685cf0b8483d8cb085c31b5c041426f993e060464741b78b12093a07fc0ff01f22e641cd8b89036e580c5c2826f172e0b845ca8127171a170441e42e1836e2e2c5c49603170a2e6414ac3bb03b509be0db8b8b2c062e145cc839b17120eec07f860303b62e520dbcb9101f22e2417a8301173209bc0ac817503922e2c1df805d0a5229c456840ff81f22e641cd8b8f0b122e240db8b9081f34e8407f8ad114e203e45cb8b8f0b7a0a5207ccb8501f22e645c583b707361ee45ca81db171103fe9d08b8501fe03e45cc8b8b076e0e6c19c8b890ade0d643a981db172a1ee45cb8b8f034f1cdc2de879081ff03e45c58b99170e0e6c2d885c90bca2e5c9d08b8f01020a545c88a71049e2b4207ccb8b073603e456880ff172e457c07884bb0a0a069c42085f30ab62e4207fc39b01f2535456840f982022e1c1cd80ff01f22e5c2e483a90f524e5c3a08b9517162e641cd84ab274217c4a518b8505da21d207cc0ff172a2e641cd84ab274203e45c640ff873612ac1cd850302022e3400780ff05c22e5c2e08295171d0b86a2a839a852b2e2c5cc83b70e6e11241ac8b8881ff0ad407f8a7081f303e45c2426f86aa2e22134d01306b90966b01875e84772014401882310660962116d3412aad07b627b85c708e6523a0c7c6dd01462e8a0bdc5c7290105b62ef80a317f5059e3a983fa81af008c04d40cf86c60d6c21f4093805e52fc06b8495055e0a640b6818f02ce0814a5f8093038e52bc0c9909902163e2a049c35b040a52fc06d80f529b208b48de881705ce05ec06780bf00120e0c0a9809303da09a411d8115204d024e05f852102f603eca5f83a522820cdc14a82e1281e09bc7c581f709f21bfc04983e90e850b9e1d281f322820b847c59363007e0e0c14a42e1824208c48f193af23dd0a5636690270236478a0c7c29906b652fc15780d7074a1d3c3af80dd2a520614a9380bf01b60e041c181f3045a0cdc4678733031e09f4355969c831f4564195416d853252fc15780d7074a) (ReplayFast.packedGroup 6 0x59e0b3840682db073c07f4037820200da0adc3cf039e0dfa0a4c021020207340118148804300841b880fb02b609c4076847507aa0e5424083192c7a0f5c01783af05721e2a0adc02106e2056cb1e83d682b700841ea83710a7203f402e402180c6123c07d846f07660c5c252814b27e623e4427802109be0f02010c06308de123c252802106ee0e5406783b3062e052c9f988f9109e0f1ca5f81568043018c010414b8bae04fa052c2d7047d00de01b80a50755052600f83d6827f007c1444131803e026a07dc01f07c203ec01181c5058d03ee170831f003e0f841a2802f073e0dac11c8034816f061c05b40f98e6e15d4a5e40f785520c0c17983331f8103d63a8813e81b748fc36d9240817f1724031403180620c6c109844c814f171c1f140618202009410780610202009405f81cf01b5018605f8399014e208440f883310920182053c101004a02fc0e781ef0732029c3f293a106d9036e39d837c817f09340808025019e029c131823f0722170c05f815b026902fe1cc823b036902a608094d100490296052846301520dda052c0a701460dfa04ec0370542028c5ec406f87da55ac0a440538a06507ca254037814a029c07f403185fe46fa00fd63d00de1624067858b0ade00dc00f831508860f3421d8753034e0cc40e7838b004311ec012401fac0658f403785890b1654a4a938379070615bc018801f006e014c01080cf02ae1cbc1b2818b010a5a4c04e82cf2b4e02fc17482af2ca20a6205fd5f50bf102767bc82af040a0a62029c0372c0658f4037856f0b12162c018801f2a4e0de41c0952901ba07ac19b80bf008607cc02482e90e5e53441579687053100deb01963d00de15bc2c49527076254a406d80cf08de12940e981a706e200dc23d8296806f01bc2c4963d08de549c1d8952901b6580c01082968063033c232848d062e123c1868219058d007ea93838306f254a407d963d00de1624067858b2c06061401884b9097a13e4aaa80f7003e54acb6b82110ada168c28e90cb006e18b431d93970e3209dc0f280f506ca097a00fc0f7006213e403795552a4e0ec41bc83812a52036c2c585892c7a580c0c280dd03d611ec05f809d033e0ca4029800f003e0a5c23740f7806201bca9484bd2a4e0de41c080fb0b1206143df969d0d765bbc2b681eb04221474af88743033e0ca431682de8063549c1bc83812a5203ec037858b0b1258f40c280310f7e1aecb7781eb0422515c04e819f06520b7a04ec6f9034100c603785892c7a00c423d8020806301bc2c5963d00ce030ca9383852a5201bc2c580310812155426384510f461e7438d96810cf500c6b1e8067013a549c1c183792a5201bc2c480cf0b16580c0c2856d0b4616a428e84c90d8e1b2c07b8177006e00c4316863b272e0a9413b81e503ee003c35180f5833e052c098409daa4e0de4a94806f0b161624b1e867f2dae1564b4e93f501ba07ac23d80670caa02fc0b783ed033e0ca402f973d061a007c007407b97e22e840ed8bec80df01bc04e818509fa161c1e8870080df027410195292c7a061403785ed00f60a9c11985c90cfe20d407a81eb06ca06a207ad52706f20e040c281a30f765ce419b836480df03d404e82032a5204240e1963d2c0606142698503214e02fc037832b01f101be0f5804100dd03e633e82ef2a52549c1c18379030a14e40d187bb2b4e0d9413a83012cda087c0b680f9206a3ff4819902d0a4e116a07cc0f907e505b60d780f903760b1c1c382c481f3073c07c816d014e063c1a48034843f19f410f8bc7039e2cb210fc1af061606cc33790d8835f40d4819842d205903d6b018185013a54a407d873101ea549c1c082030212070cb1e81af03465384167821f05270acc15882d105260d841b7858106e90dbe8e781b30f6a2f621b0c361073616041ee8f39040a2e7a149c36f06c20a4c1cdc20519450dbe80e9023084e105481084bd203d0b466b88b3d193e561c102901d0a4e408a158c2d1167a327cac382b085a30b441b7837586722d021b7c58121a61f841b0c20519410ce66be80a517b50b467ff9005082a109c80084bd20050a4e1ee8292856734b46958d2f0e162f1459580a50527160482341afaa5207ac0c2806f013a54a407a81eb02aa549c1c282030212070cb1e8185059e066402085cf017e183c2e48293214e5b5c34382b3035e0d5416841af835e49d408d903e85a32ecc58d8cf319ea33dc26c82d0856734b43858bc516560294825409dac7a0acc010952901ea027419c8041017e0a4c7c24339856606141b281a4813b0274159c2b3030a54a40f581a2856754a406e963d2c06061406d80fb017e00fc0ab94d10e620acc1b3846f072210fc232801f040a0ba41d380a320350acea9383b12c7a0c040679603052e119400f82af039e05f414c80f90ea616840c4429782ae033c2468377091e12941ca85a1078d070e0c286c9038507de237848d091e0c5c1e0837b0795070ea9480f5017e0a4c24e867f0639062e3df81c282af125423782bf0919019e0fb8156807b0f3c1b795e70895007e0c58092803700bc00d83a7052e0acc00f83910b4e00f41e783e7087e0dac192401f80360acc01783a707424e841b3801f1136237c19286d1087d006e15980670d220d841cb83751136239c41194950142006c078845880cf0acc1ba81b10672)) (q (ReplayFast.packedGroup 6 0x4e84146810105d205243df9636805304040128365020205240148017012500de08081570326565a012c199033e096c01080a9004a008c9a888bb0136168c01b80dd016d096e01082d7004205f41a78149039a0e5c4558130801f10bc00742598862003a12ac42d001d0216042800e849b1364007424b8b02003a124c4e5001d0916215800e848710a4007423f886a003a11dc57b001d08ce212800e843f108c00742198842003a10ac41f001d084620e800e841f106c007420b8832003a101c417001d07fe20a800e83ef104c00741f387f2003a0f7c439001d079621b800e83c710cc00741db8cde003a0ecc66b001d01d62de807480d3194403441d588aa452a0b5c3b704d105960b2816a83a70b041614171825205c205ec0bd0035071608082cc8027004c5a441c38ac21ac20ddc2bd029106be05f933280d301a42008206809f18bc02741ad884e003a0d4c2cb057e122a0c7c2eb05060bba0c5c689065d032e3e187bf0dae032a04bc0970a8214fc8894137a21a025c2a19224806f040401b805580aa008c00f80e681b704dc37080db0dc21b7c3729246830f017c2638720830b195c075c0eb081d05ce16b82db058232a20a6c14d02a2068a0b6c28108da003a0b3c4d7001d009e11280270d4d056e33e805e82970224a05414980c6015205fc0bf0b92015208fc63527c5045e017802081ef07a41444039807203dc808825320ad03de128825522fd038e11a81e2815b11ac07b800e80a30144ae6805f88ce017c007407b8496003a02ac78f007a008436b8464809b0f74007402183a611bc0108371091e06040984021809a11ec010404d804a0082007c04d1af602b403d804d001e35e41d1801f1ae635c42df80e2801f0524026801f1ae60f346b8811f167a02b403d81170eb21d7c2ba80551882028c8368109001d0156026814b193e19b41e681170776172400f8d730bae02b403d8d710b7e06b41c48cf300aa182a0a5c04d079a44ac6bb83ad003e35cc08b8759077617240a485d7015a01ec6b885bf023e2cf40d686bf05921ec42f681090ebe134c6b7806f0aea451c23f92b0829301340a48d77003e35cc056807b1ae216fc08b814b1af20e8c03a414b809a51541e641498ade013400f8d73022e089484288f30faa096a08fc04d1ae202b403d804d079a040408f86131af217141d1801f1ae6038e08b80758e6e01d2065c78f007902b605680fd059902b61e6804d803e045c0a5807b039e01345ac80cb0ea60d64071839501361d7c8cd88ab11f2213c05682d327424e12056c1490c0644ac3dc8af3251e0624b0583bf161101360a48117009a032c30980ac809b007c026414b81fa0b340a4c149061a073c03d8023003e0fd20a4c063022e0c54065c3b706b2032c0a48331061a073c03d802500464d4404d843b0b62580c0ea84ae8293032c0a4807b039e2d5c5a780810261052616680cbac7a0522026cdc1019601ec6bd8315039e2d6408b804d1b92184c6e581811b71032e6e083150b96045c065802326a2341c1aa8d7b1b7202b42ba81a70c26372a0a4c1491b7e026c1db907b19660afc17b8db082930524011807b0296045c1ab839711260b5c0408149169d052e0e78b56829341ec08b80e302920d5c15f814b1b9636fc449828318a9052e15f839705ee36e40608db0829332dc658826f196502b6056963d05cd047e6bb80ad167901ee1c5811702922fbc2e4807b22b62fa43ab85ef0ade052c5eb835907662fc42eb811f29760e3cadb407b871605245f7814b17ae045c1ac83b315b61ee45f8807b17da580c1df82dd17d20724449817506d205620a5c14917de0e2c056861317d905265eb801f17d2045c0c08be6823f045c56d82d71125045e08b907b1a56351408f934f233658f469e411f9a56047c6a188f111c2562c69d411f822e110c05686131a81045e6958b2d039e2f1c166844281c70ecc1db8d448197045c3a887571a890186030811f024248ca030cf9f024a3f52010c48f01960ddc2378395019e0c5c252814b27e623e4427806100421b5c32d87c3091a09649474061862e11bc0a584a527e6018447840cb86ca11bc24783b306ee0e540678317094a052c07193f305a600f447888f911c2213caab83c709be1a2c15a81570782032c0bb40e388de0b641ab8893026102ae3dc83de814b12b41e74067872e0e841d3406191c2562c0e9403d8042040407d814900ce018400b803d056a055c28883e50b565bac024940f077e0b5201ec02100ce03ec0a480a500c2005c10780fb004205240338061002e00f41718299015605f41c88101003e038c04d40ab8202005c0e782af003e0c9404d8759057620e44799084807b03ec010814900ce029410a810100c2005c35580ab04f214440ad81d904160d9490291fd091200f2055c2150d560eb42d596eb01560f9413b8209048a5b9c1b28680815708540ec8049015607fc30085fd02e61d741b290d7241647f4904852b02cd056e1b2902a80c302940808025014a056c030816d074d029623d8093014905de12195a905f5029623d80378202003c01b817701364e8408080a505320abc17482052036525ca7394af205e40e42a4900882ef040405282992c0654a415782e929b21db2033c0fb004205240808067004a0922033c6a90b9a040423d8067266505be1be81cf0269) (q (ReplayFast.packedGroup 6 0x4e67a584871f8904ce7d69263048a49e2097c12f03ee08547de412f9f96091494e402d805a4b347e9820b254904b697a82451fbd04ae12182591fa103c63a8919b211a1dea068c0d101e208641198fda81e33f140f792d481d33f2412c929a81a33f7c985821f25b502f67f592e504164afa04fc0951fb63edc12a8fde812b025495681ef2569025612c800f2615020e0418fc51fb607fc7db408381064ab410f92968107003c10592d480bb091411f92ac80a34b7c95c820b1fc500b60169299042a3ee2016c24502e500ae015802d036e54a41b2812d02f100b601680510056163412f40518056020c016c02b0a0a097404a81b101a20a0c02e8a8b026600ac07881c7274252bc016918f03ea03a42fe819710ce3d8a016c0d100ba00ac3f6809503620a0c09980f1005a0894a1881c7274252bc3af815f00a2017c0cc87150be6065c0c8826903161aec0df82211fdd017601580f103960e0c09e8139011a169404f82aa805b03c40e583812862071c04a81b1050600b40c9818d2d760172016c0950362034414180f1027a02f40e583812862071c3f6816d032e0644016805c817b00ac07881cb070250c40e3815f012a06c438a85f3032e064405e805c81a300ac19e93a101a2063a04ac283012a03f407f40958472097407e93a1012a053c0af82b502562e745d68ba306ae17040b4412b812a0d8c0c4884911c204aca4283048257025401583630726057c15a8bd3182e224c1bd8c0b036e2f0204ac12b0e1e1c54381815f04c64e8414182b502022e7c4ae8be517c62f640a98241077a1e1c0ab94850e8a076c46f81f11e524c5c25381dd0d821b0c405809505f22f12095c02b02be145c9d082b50a6e17c42d8822f014204ac5cf8be317b2054c12087630f3104ae015822f0256072c1c09431038e145c2f985370506065c0c8802d025d08be117802b0a2e564a0b4cbad02d22e8a110c221042a476a134d2771f560854936422f8056145c11785f284c700ac2c6825d0056097e28985f30e0614942f6425da742063a12dc395072603fa033c0671fbd091e12392b325e609147ee4247848e4aa411f8fbc848f06b40078fd6842f1fb441d8142835306a41b382b7074d08360ec823b0f01018e03180208183113c106839100c611d41cb93a1003e0db41c680c107d508361c8802100fe052423a8397089e0d5c1c688930419084e939925904064992106c01f07d5061603b8184805f53cc9fc93e3028500a601780290406095490f4207840e42b485882032175081e10390ab04aa42ca103c1ff043242ba0fdc0252781077e0ef906920aa07fc82441df83be411c101905283bf086412a904283a75bbc06341b9807e58020d3cfbb03ee3f220ccd2a7259e082c7ea41739f8e07dc7e9415d80961284a07413b827650fca41413b8e8e51fc265407f82024e8409d817300fe16340ca81c703920de41c182b52cda5804ad3963a80ff0b5c9d0813b02ba180c1608cab038a2e7c1d18c8d0202007c073807f00ea32b203fc10105ae01fa0bcc589270d05ce09d815d056a0714281801f0ebe041c030415da74205ca09dd3a10929041e11281cf053503b64078206817b57c43048320814b0eac0528af5039e071407f40a5a742306c0768c290f5e30dc631815d105e029407f886b18b1029663180ed18520eac9d08c1b014a00d428b80bc81db30dc9d08c1b014a00d41ac8c630ea6057c6308c590102069c1478c5a817b13cc09d40a5814a02f463140a591f2213c0528359186d02f67d08c36814b02f40528c62817b041cac880bc814b0eaca7b80a5185223cc3ea80ed0277316c1368c5881db0eac279851318b2076439d824b0f0502961d5941d29fe316a023c047014a499c2a4927e814b15040fd40679f9e121c7a8403d8b96008c8ad809a805708e40158283056a00f4033813b079e0e9c34b94852742239c1b388230482097407680a482770d8c01e82b5027616f400d80fb05ca1244257403d803600f20b4c697098504ee9d0840305060e7409a83630312211c414806307fa05a4205840702760a420b1c21528d619ec8c28659042e47720abc3a3074203fa0a9c6970d262f8c0af8be0825f162402e411d83b20b1a088c38302c502de1088203254902be95b81ad261900e61358307041e00e201bd2f1022242fa017d215244207fc91b4029a42608649074025804a064c0cf8199006e0b340cc819f0326009401b81c7005200ba054c2bf15a5024e0b981d3160d01fe65182c1168100a60cc819f0326009401b81c9077e56d41c18379038e01140478043007e042403f8029052501fe0c782e90a0657d42f940298332067c0c98025006e07241df81c7003e026c01f8043011e011400895b5070a0e0c1bc838104ea2bac1b283370ebe00a439f80bf0a46077c2f6402980fe140c1a9802880ff1ef413f402f805e580201bc1c90702071c046812f01ca091c0a9402f83920e04abc96a303c100a6057811d03c606b48e89215042645ca012c025004200bc9d08025004202440c9834f00fe00a421f83a706ce0a3415b81db047a205c4148179041900a60c98025004202441a7807f0372125c0d48093006e00a2049c06309020bdc201403780c606a410284972c6e1f1436b803d072e0f1c426881b03b608f2014c063087a0bdc203402580fe040401280370052) (ReplayFast.packedGroup 6 0x1bbc0aa80330086063443e8040808712dc0ab4041804a14ec021833503f619f49d081cb031e04440644033804a05540d280410066071a0ffd56b02d904461bc811082bf1c1c33e41378e0e4dea057c0af026d039e0af80e702be07fc7d981f71f8108b6015888b05e20502083c10701ed08a632981da83ff057c10a8245252504a6094927b03fe4972094c3f7040604a2107d26924ae095493340d9811a19f2058c27901b102be05881e3015d02c6058820f035a4a52058c0b12541086687290df040643b2094d25b0432495a058c1ff259102be09b821904aa4a42048c0b1015e078c12192ae807b01ec048803d0252056405f80250112007c11441d38cc2074a114d18703a6103a094c03d003e222a01ec07b007a042c048802b042e04a409bc137253e4a4c10892aa826f04dc963820325d504de0fb824325a500f60858091005600f4107821903fe01ec10b8129254100f603d8136802b00f400a417b82f600520abc157002905a60b4801484430b3400a421fa8420052055c0ab0029029e053801480a7014c00a41ed83da00520fec1fd0029082615380148117022c00a41c5838a0052102c347002907d6451801483e3492400a4127824e00520eec2ad0029076e11b8014839b09cc00a41bfa84600520ded455002906ee2558014836f501400a41b1ab3200520d4d0c70029064ea22801483134eb400a41878b1200520bec7b9002905be285801482cf13f400a416589ee00520b1c5f3002905762f7801482b317b400a41558bd200520a9c5e70029053e2f280148287178c00a413d8b8e005209bc0152766024409b81ad04aa04a496441378056085c94881e302524a52099c07d269504a600a85f32726508208bc1a5004a068a03ec28300f9042611f930a81f7042400a402f805e01c407d402f802a042401793ad01f604a4a1f959882174ecc00a40fb802a171ca79812904e500be00a850d0b8e00ac2208273025200ba077c0ef01f63f541218fe281f7096412292fa81df4ae47dd81e5254d039610882331fa9038e02d805e8143007c050801481bb00540158091068d033ea4780148197163400a40b3802a1634000408d8a06005203dc505002901d62f8801480c7448495c85492529015e0c4810b01750156234807a8063141c0158723028201540a140218906121c826401ba46607dc90c4015802a01d401080b300ea00849d0801b01f60054015808d00ae08240d48031004a018a018c0750042006c07d85070056050c0a080cf01ca012403a80210056032c01840cf80ea008401580dd01961d7c11a9254811b01d408b40638196033c03a8021003603ec283806301c6093c2c580ef011a04ca09ac05b1fe9048e0158f57019b065425d405b8056011402d40b3ac7a0332051d5ff0a7501d60808074810b04d400f80851682028601583470a0a12ec0ca80910165021600f8135038a01fc5ed80850142028c19c8123188a0a2c193868b0d5a363c6c682490279021608081352742328c00f809b1a5e2d040e28bdb010a228c2c684fd0b6217246c783a31b221d4c3af908511e223cc4008839036a58cc0aa845d06b6009498d834a810b007c04d8b412742328c697807f1b224214479881903b60d6c10280850479048e09a80a1291e0ce2085c16703120b1a058d2f9254a095497740978162025a06cc30701b20292073c23f041e06b47d740c9838200a205dcb3f16ca039c58e801f013603245b18b2f06a20bd405d8159026e2c2a064cb65003e032404d40e796ca008459780e702460a242c496030c06042a091cb5b0042039c5b2941d11e61f54597835902d65bd40ba8733039206ec1df87b90217053c58540e796c62d9400f80e7019302045ad40bb96ca008414a837b058e44ac57a405b8096050a01ecfcb007a4b44097875503ca4b843178162807b3f2c05d803d0a16016c94e85f702a6045482d40bb8bc6457a02dc25902c900f606492d11f9600f402d8153253a096497080bb0cf9016e03f810b022a489c85a905b02ba4a7412c805b25c103267e581e5019204ba05dc16f02a64a742858717244e02ec0cf8fcb045208748c2812323b902ee05d8173967e01345a0416f82a64a7496c817304aa4b84125803d06822d6c0b7870925ca122482d85ab08bd05be94e92d904aa059633e92e082a7054c97084f72295054e3aa918502a601141188fca82a70fbc285811c829309e409fc149027d053e14a82c682932bc4577835916025074479938f029e05241df81c902ea0d7457b414f859a00820a4c25b2cda22aa09bc1752b2d03268a592e08183489c101921a81770f1493740b1816206b412a922a816348440f19214812f484c91b8029048612f49144075804200540608149039a0e8c0be816f0532007c03a809a80ab12a40c34017812e04da00ac01500aa005c2e580c902ca4d0c0de80bb0162002433c40fd829e054a02ac0fd00a9062e0c5819325b607dc97a41938486080c965418ba56a4a5c10892a283130924126803482f30de484b417382e6087c007929c82e73f2c0ff8fbc82d350c415687bc82bf057c94f8fb1043e4a420afc15f001e082c963415f9f7e07fc7e6415382a64a8a0abc5e7097d054e965820b1fa102960528c42829f053c0fb82151f6d053e94b82451f8904f60ec822c826704cc7d69279042a0794937946b250d)))) (q (q (ReplayFast.packedGroup 6 0x1ba49348157224a00d40a38723040205f410d80b723b25bbc9e140098086032c0c3802f007609140fb807b009a564c004819d1eb2014c1ed80492e3a1f6408e802d0a560bf2029c0cb03ee00bc0c3803b00860134122802b02160a0c05240098086032c0fb802f030e00ec1ed802b009a02541228fa50012089c7b440098086032c0fb802f030e00ec1ed802b009a02541228fa5078a01ecac98141013201240048f5d0e160cec1428f7c809b00ac0cf8195009a443488c821b2016442a026c0cb033e066c0c3804d0c5a5acc0298ce50e16351c1af873b24d5014e80595bd00a50136065802b033e19f40c3807b0cf6522432986590e3e05f4026805380a60cfc19d91da80a713048e1404d8e16353c6a38d4901023532021c0cb030e00bc01d81f7090612140079057032a13c201dc24307b601ec015822d266a052c0bd943f081e1c7406d86090bfa00d40798043090601348f580e1262d00be0658243048a0f6c03d8001030e00ac080805308f204f40179593028200ec116933500ee50fc20784511f323e0c05a8fe10c7e198414381510dc603bc04b837306860194076887a807701ec017959300a611e4065824503ee0f6c043802d017a3d6401d81030a5621649cd8073032e3d740a3816106020c4c1918f6880e73d64015807b0282564c23c81a11f4a01cc1008145016902f603d80cb005e0f6c043802d00a609140fb819d1f4a0f6c03d805f0c5606ec09b876b0239021e01783db00f6017c0299593018a46340dd402f80a6032c1ed8187005d014e0658033048609141ed818700f6014c7f2822d025d014e0658033030e00ac029808703a21f2c03e4087848607dc9704053819600cc0c3807b045a04cc0438052813f027c0fb82451f49027e7d1821524ad025604a81f7048a3e4a04acf91042a483a041c00f0dca1ba403d802b01b63e6410a9491244101760158204801f0174041800f038603f2041c05d001e020c7e28fd104223f7a041c08303ca085496d4083a5ea08cc965405d801e017404180d102aa4c7411992e481070254007808302aa02f204ad14b02de19f202ec00f00ba02540b7867d01a10256007805d01a2452c041404f809e06aa02ec1551fd5003e02e800f07b6027c04a80b3097a071a04ac00f00ba04ac096400f81b201740848095001e3f440d68fdb029e3faa007c05d02120254007824525da053c98141099c460914788409582b206149df81c680bb02540e581a300ba0594067817b009606dc7fa8108836f05940bd8471027a1924069405d812a01740d1cf2b1dde18bc0fc405d812a017425b81e30186099c0db914b2616068c311931883c7017404680950cfa4ad20f0d18f001a00640f0405d83c6072c951805d030e072c9518095256a463c006801900ba07869df81e083c7072c04a81a72296042608492f4839702547db8fdf038718bc1f6862f1d1a033a04ac0951f6e070c7ed81e31fa2072c7f381650185068e0b288ad2152068a0e5c1c30ee63f6a0e1c1a70386155471180a68387388c0ccc0d304cd025604a81ef03321d541189196833307940d381991e22070c2aa80a68387069c0cc8f1101a7033c053804b063a18042fe80d30a45069e0c38266833305540dd40958cd202540f292a302aa4afa059c143231612dc2ab80b282bf115c41d415b823602ea0abc1570422090c86e4157a1ce07dc87040e981d2080c1198fba81cb03947e481e5259d04a60cc811d834e091410a929a82173e4c7e282531ed1038e97081e51f9500f601e807b0056042c10b403d81c619f403d803c81c701ec071803d807a05b2071c07b02c61bec0944015802a038c10182331f7902ce0ab85af01660572071cfe504164aea021c483048648fa019c043019204740af80e327fa00cc0aa807d2346065402f411d81c64ff4021803302aa065408e815a8223156c088415b81c6010c019819501924ff40aa815a81c70324021803302aa0654ab580e302b655ac0ca811d830e4efc088c8ad037203ba071c0c9008600cc0aa807d02be468c07140c98e1e1c1c021803302aa007c0ca81972ad6017c99a8058808700cc02187070e1e032408e81108373035c0834183820e4b0498f8243260904760cd819f038e569c13081c9077e2332088c04300660324ab58155003e1c1c075c0d70ebe041c07740c98066048c02140b7816e028e051824303ee4b72051d29904224ada04bcf5f1eb6090c7b04043aad612ec021803302aa217402b80a32aa21adc35a805f0c6e00140e3827b28b6066c9bf809724563dfc82f825101fd028e0e380430066055433e805f00d65374ad381b9033e1e6c19a80a2816f4be405b92cc8147097408881c8812f028c101921d012e4142051d0452422025e08c811c81234b3c97d8203254d010e0198155008601f433086650cae102402b956b0442041c97d91e301de088c0cf9276808700cc0a78001038e01dc0754033808619f4021956b006605b4057801f00e2103c39a80bf02b1010e064956b0e1a1c1c0be86f50e1e010c0578071003e103c43296ef0352024404b807f27ee07ac01280a28193032437a81298a4a07c2064c07b0411010e386870703fd0106094820e806700cc24f801f0cfa055402a84bd096e071c0ab817f03065caa019c07b0cfa05540208033004a21f40e180c68083010425c81568083) (q (ReplayFast.packedGroup 6 0xa8c34c801128063d4a016c75f020206e40304027800e007c06e809a8017001c06e81bd0016004c00f80d715ce0e545c18815162a565c0ba816b16d9002e017802d001606f400f83b70bae0e5c05d85c101ae03dc01393f311e223e4470884f0f2a1e5ca4283c70d1604fc15f82b527ee05dc05480f9161900be0168b3b03022dba016cb4b003e035c56c8751004e03e45a0400b800e032c0934007811a00b4003800b02c600d401280e7015a1c1c38a81bf0d461f440174035800e00b400f8039004a00d201cc16305e24e4c0d44035803e001c0b680fb04cd00be01e8039029100b6003803d005e002c00f802d0156026c11d803502da074c0e840358312222c32b82470cf600cc38a8631016100b6016802f805e00d4003801f00765284027403b815a01141f886392b7a031a01ac02f000e00d401e80452c02073201ac007005e02b41149492805f001c07d801f04cd00b60038163015e4e4c10f400b800e06fc005803f003e00f406b85ab059e04ea005c01f005a00bc056800b02c500be07380b9015900b600f803d01ae03ec01e85ab081e463c2fe80df02da0b3c01f813a804f0d8c1ad8b2a80431dbc3bc906c8023046c08a8fd4801f03a40284007801e032c00881a7030e048c04680070372078401d4011801e061c09180cb011a000400381bb0372002c238813d011a00340bd80ef0d3e1a940f3400f830e048c04680070196003c09e81bb002207340ed805f0dea5bf40dc804b009a56f418e400f830e048c04680070196003c0ea81b90ebe04a2007c08d000e048c065805f07da55ac06190a90fda003c01080270422079401a81390175009e007802700ce056c7a840278242085405d848720a90086065808d000e017c3aa81bd030e048c06b800500423f3c97c8f7f20be4ffc12b93f70de603fa010c0070196061c013823300423f4a013c0070196061c96680218ece56f4026400ba7260162003c08d030e048c06b80cb0002014c0a780070042001c0298195030e048c06b80cb0016047c3aa81cd03b607b438181790391002e0918053000e00b40058187032a032c008809b0372009a005c14f019600040c394652b7a4f8c23881050016076a016c1870ebe001c02981870246067c0dc9277005e518c14f802c805f032c0c381b901ae00040a7802100220242010c071287e11040db93cd03621ab40b8400780a606f40c38123033e032c00380690042074444596ef037249dc016c75b25f500860af8187033e032c0dc801b061e024200dc187019606e493b92a7246601fc1e28172800f061c3af80cb030e014c09180c9037a067c04d819501ae01cc01087330372057c2b7800700360c3c013c027042207dc0314027a536090c96f401b80364a6c912926d090604941e28b3e803708440fb801b0ef63bd493091231dee00bc09288cf11a2151c2a28b410176220c2594021830e032c06b819f032a01cc0af809b004e0c3c0c380cb01ae067c0ca807302be06540c380d70196071c01082cf00fe046c01640278146009c024877500c607dc96f407382be074444596ef0306008408d81c7059e5a92010c0bb01ee001c0e382cf0041014e0de819f0196061c029946503a2222c33b405380a6061c091809b032a035c06586d700d2071c03a813d02be0b3c0dc907925d24b1408d81f309d1014e0fe81bd030e048c0cf819b019606ec0af805300e65bbc14e81d106a606e40484073866a5ce4ad384ca80a706ec0af81bd030e048c0cf809b032a032c35d806900a6222c1e44069830e1d7a029d11b0daa014a024c0270ed602da008c1bb2726076a006c13d01a60d349ad804900220034184406584563e54118922a80bb0004032819900b9019612282431fc901767de81e52575016623884cd03b5014e96192e703ee4c1a026c0e525f63f8c10a92de80931264ab540438092010c02683ef26b6033a026c043032e014c0268195001a11c43aa83ed0bfa4f0c7b140538086065409e83ef07da00342fe819727861aca026c0430002065c0ca87551ec601e49e186090cb90126021804b063a18042ab80490fd9010e0ca805d032a010a024c001014d010e088805e80771d7c07740358422046c7a54031806a038c01882151fc900d697e92d104663f5a018c21101c5009e0138212805b40b40fb902e804f00c40fb824324d1002603d802b0196061c0048027006a04d4116803b0086066c0ca900b0fee00b4112836323fa445c92b91c1057e0d0c2a48068805b01ec09a802b24c200b4017c3c5243100b6015802d0caa474c10d9218805b19eca2b8631005a5acc0174043804e032c03d8187006a08b409a802b012a027c1e282250fee047201dc0cb0cfa00d606680270012032c0c3803b0196009c03d802b028200d42fe95c700b100ee03d802b00be4cd4086403580f6016c18e4031a4ba084492b402f8d0e45d492f8227242d00b605f817d10a9009e016802b019601ec11c8217033e05040c3867d00be01dc207807d0cc2020c01380ee805b032c0cf802b00f608e410b8187005e08b4097802b012a01ec0be83530ebe00b408e8225057e00c401a93a10c3500d639b87570ea23562018c0f50a6500be015807b0282017c01884c700661c72004c07b07b600bc0bd80430196061c017803b048607dc1ed807b005600240c5805f2442067c044819b032a) (ReplayFast.packedGroup 5 0x27400380ba80130014007807b013608ec00482190022003c03d80d70032004402a802500820f14007807b01ae005c0368014803301540878119040e077c0b282ce802b2b640d9947703bd002600480548023003c008808d04b90046007802902aa4914007802902aa0302007c005015d003600280fa8013063400b40058006032c00280090cfa01ec02140098012032c00280110019002600480bf00ea0594008800503220024a7780bf0196006c0c3832d0166041c3af800e801300140658003001219f4006c155008500260068009000a065c00d8019002a075408940158036032c00180148033001400d80cb0006006400ac67d0029006603c826507d900360b280090036032c001867d0061002600281970036032c0c38003277e468c45680b303765bbc39a805d0dd9001606580030cfa061c002807b0036032c0e39597039206e43af84bd06f20e0c007815500f6032c0018755093e17dc13e82ed03824952002c01b000a002402f800d0472002400d80cb030e06e43af804c801b006c065818707de0fb402d95bd03720392004c01b0196061c00481a7097603aa004c0cb0002006c0c3800d014e006407784bb0371001600180cb000a002402b8001030e008401381db2966029a013c021000a002400180cb00ae00040c38019014d00860c380050012000c06580570002006c0dc802101dd0016065801b000a061c7e78003266a478410e922b2b2e063a002c0270196061c02f83ed000a56f497d40058196017c01380c325f2001496481870136152489381970ed649ca002c0cb0056006c02f875500ca0012013c1871e1e029c0ed94b325f6032c0c3801b00be1d5400281b90056019200dc195002d00662af80192981005e25d9597038e005c0138003004a063c33e95b50035009e05f81f4802f000c3de95970142000c0c78025038e56d400b81930cfa006ead38260802f071c0358003031e009400f809b0036050c0d294dd088e1d7c001818f008e005c1e28092803704f400181630196057c3af805700350086006804c8023032c005c0030cf9001e1e98ad88007001c016801f0ebe13fc0658027001601fc04581010372000c08d92330e2a49c2001c02700160404003801f0372032c27f80ab024e022c0168003011e1344008875f00fe410481c8715004241ba008c75f038a040416781b9006e00442ba8c0317b630145d28397102900460e785750109000e0168007003e1d7c013800b020213fc0658011000606e41514011800e007c3af84ff0196049c045802700160044351402d800e022c00f875f09fe032c09380270016009401680118e2a071408080cb0372))) (q (ReplayFast.packedGroup 3 0x84002801d058e02fc0ae875102ce00cc11d81d9233603c447888f30e6620043ea81dd035e08341c783ad16360c4400381b4804f028400e801b07762caa012c0a1026100860018005041100760508b4b0037028400182c7000a006c1db8209003a0d643a9801f0512466c01088f2803b028409880a100360edc002919b003a2cc40b58175038e07ac08b401d8006028416388f9109e006c1db801d1631006e0508b3b014204c400180a1000a08241ac801b072a0b1c0f493a1162e196c42580218faa059c106401b8142088457480030142088456b82c7052a075a00cc167047500560018168801f02fc03740078142) (q (ReplayFast.packedGroup 2 0x28404d4001800600140ac815d0f7a000425c84b72862003c00580108003001400085af0012148c0bf801702990026001800502ba00cc0ac860101aa0fb433e8015097a0022003c0030142007400d800d01760b1c012802315b2009c00380132da61112003c0030142009c00680bb003600940118ad90b86) (ReplayFast.packedGroup 1 0x3e0014003800d000600240a98001000a059c00140098ebe002400580050006006498a400b814206e2003c07f000d000e00182088013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37580 : (runProg 6 (evenMask 217) (s37580,get4 s37580 0) p37580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [51, 53] [12] 0 0 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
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
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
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
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h60 h64 h76 h79 h80 h84 h91 h96 h103 h106 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s37580 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,Z6908,(R u1 Z3 1)⟩,⟨Z934,(R Z4476 u91 91),Z7636,Z934⟩,⟨(R Z1791 u39 39),(R Z5174 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2508 113),Z5864,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u20 Z147 20),Z3707,Z7083,(R u20 Z147 20)⟩,⟨Z1148,Z4615,(R Z7717 u64 64),Z1148⟩,⟨Z1935,(R Z5514 u106 106),Z1935,Z1935⟩,⟨Z2681,(R Z6292 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z353,Z3980,Z7310,Z353⟩,⟨Z1307,(R Z4812 u127 127),Z7810,Z1307⟩,⟨(R u103 Z2063 103),(R (R Z5607 u96 96) u127 127),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2874,Z6580,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z542 76),Z4174,Z7536,(R u76 Z542 76)⟩,⟨(R u93 Z1489 93),(R Z4900 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2256 60),(R Z5720 u96 96),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6811,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3530,Z6963,(R u65 Z29 65)⟩,⟨(R u20 Z997 20),(R Z4515 u96 96),Z7654,(R u20 Z997 20)⟩,⟨Z1826,Z5426,Z1826,Z1826⟩,⟨(R u49 Z2525 49),Z6008,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z247,Z3759,(R Z7117 u64 64),Z247⟩,⟨Z1181,Z4674,Z7742,Z1181⟩,⟨Z1963,(R Z5533 u96 96),Z1963,Z1963⟩,⟨Z2764,Z6408,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z371 16),Z4012,Z7356,(R u16 Z371 16)⟩,⟨Z1342,Z4832,(R Z7841 u64 64),Z1342⟩,⟨(R u109 Z2128 109),Z5643,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2891,Z6644,Z2891,Z2891⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4336,Z7553,(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1509 29),Z5105,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2312 45),(R Z5748 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3199,(R Z6828 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,Z6990,(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),(R Z4546 u96 96),Z7674,(R u29 Z1044 29)⟩,⟨Z1848,(R Z5454 u96 96),Z1848,Z1848⟩,⟨(R u49 Z2576 49),Z6084,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z287,Z3826,(R Z7162 u64 64),Z287⟩,⟨(R u20 Z1207 20),(R Z4707 u127 127),Z7766,(R u20 Z1207 20)⟩,⟨(R u103 Z2015 103),Z5557,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2802,Z6472,Z2802,Z2802⟩⟩,⟨⟨(R Z404 u80 80),Z4043,Z7499,(R Z404 u80 80)⟩,⟨Z1375,(R (R Z4852 u96 96) u106 106),Z1375,Z1375⟩,⟨Z2198,(R Z5668 u91 91),Z2198,Z2198⟩,⟨Z2990,Z6704,Z2990,Z2990⟩⟩,⟨⟨(R Z722 u77 77),Z4383,Z7578,(R Z722 u77 77)⟩,⟨(R u16 Z1612 16),Z5125,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u45 Z2337 45),(R Z5778 u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3314 u96 96) u127 127),Z6849,(R (R Z3314 u96 96) u127 127),(R (R Z3314 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,Z7011,(R u1 Z100 1)⟩,⟨Z1124,Z4576,Z7695,Z1124⟩,⟨Z1864,Z5479,Z1864,Z1864⟩,⟨(R u113 Z2615 113),Z6196,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3874,Z7251,(R Z323 u39 39)⟩,⟨Z1230,Z4762,(R Z7786 u64 64),Z1230⟩,⟨Z2047,(R Z5586 u127 127),Z2047,Z2047⟩,⟨Z2847,Z6525,Z2847,Z2847⟩⟩,⟨⟨(R Z483 u12 12),(R Z4147 u96 96),Z7516,(R Z483 u12 12)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z4872,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2231,(R (R Z5697 u91 91) u127 127),Z2231,Z2231⟩,⟨(R (R Z3049 u91 91) u124 124),Z6773,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4435,Z7606,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1734,(R Z5144 u96 96),Z1734,Z1734⟩,⟨(R Z2456 u64 64),Z5812,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3372,Z6870,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3458,Z6920,(R u1 Z13 1)⟩,⟨(R (R Z983 u84 84) u91 91),(R Z4490 u91 91),Z7640,(R (R Z983 u84 84) u91 91)⟩,⟨(R u103 Z1808 103),Z5179,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2512 113),Z5956,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3716,Z7087,(R u76 Z172 76)⟩,⟨Z1158,(R Z4651 u106 106),Z7725,Z1158⟩,⟨Z1943,Z5519,Z1943,Z1943⟩,⟨Z2731,Z6360,Z2731,Z2731⟩⟩,⟨⟨Z357,Z3996,Z7318,Z357⟩,⟨Z1315,Z4816,(R Z7817 u64 64),Z1315⟩,⟨Z2067,(R Z5618 u106 106),Z2067,Z2067⟩,⟨Z2878,Z6596,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z551 79),Z4184,Z7540,(R u79 Z551 79)⟩,⟨(R u93 Z1495 93),(R Z5090 u91 91),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u76 Z2275 76),(R (R Z5732 u96 96) u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6815,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R Z6970 u64 64),(R u65 Z34 65)⟩,⟨(R u20 Z1001 20),(R Z4520 u96 96),Z7660,(R u20 Z1001 20)⟩,⟨Z1830,Z5434,Z1830,Z1830⟩,⟨(R u49 Z2532 49),Z6024,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z267,Z3764,Z7126,Z267⟩,⟨Z1193,Z4680,(R Z7747 u64 64),Z1193⟩,⟨Z1969,(R Z5538 u96 96),Z1969,Z1969⟩,⟨Z2774,Z6424,Z2774,Z2774⟩⟩,⟨⟨Z380,(R Z4022 u106 106),Z7377,Z380⟩,⟨Z1348,(R Z4837 u127 127),Z7846,Z1348⟩,⟨Z2152,(R Z5652 u127 127),Z2152,Z2152⟩,⟨(R u113 Z2921 113),Z6653,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4351,Z7559,(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1533 93),Z5110,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2322 109),Z5756,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3207,Z6834,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,Z6995,(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),(R (R Z4551 u96 96) u127 127),Z7680,(R u93 Z1082 93)⟩,⟨Z1852,(R Z5459 u96 96),Z1852,Z1852⟩,⟨(R u49 Z2587 49),(R Z6100 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z291,Z3831,Z7204,Z291⟩,⟨Z1211,(R Z4719 u127 127),Z7770,Z1211⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z5568 u106 106),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2817,Z6488,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z434 65),(R Z4048 u127 127),Z7503,(R u65 Z434 65)⟩,⟨Z1383,(R Z4857 u96 96),Z1383,Z1383⟩,⟨Z2209,(R Z5674 u91 91),Z2209,Z2209⟩,⟨(R (R Z2996 u106 106) u124 124),Z6719,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4406,Z7585,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨Z1659,(R Z5129 u91 91),Z1659,Z1659⟩,⟨(R u109 Z2358 109),(R Z5785 u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3318,Z6854,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3652,Z7016,(R u1 Z104 1)⟩,⟨Z1133,(R Z4588 u127 127),Z7699,Z1133⟩,⟨Z1868,(R (R Z5493 u106 106) u127 127),Z1868,Z1868⟩,⟨Z2628,Z6212,Z2628,Z2628⟩⟩,⟨⟨(R u103 Z330 103),Z3878,Z7265,(R u103 Z330 103)⟩,⟨(R (R Z1248 u84 84) u96 96),(R Z4767 u127 127),(R Z7796 u64 64),(R (R Z1248 u84 84) u96 96)⟩,⟨(R Z2051 u39 39),(R Z5592 u91 91),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2856,Z6540,Z2856,Z2856⟩⟩,⟨⟨Z491,Z4154,Z7520,Z491⟩,⟨(R u29 Z1469 29),(R Z4884 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2238 u111 111),(R Z5703 u91 91),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u60 Z3055 60),Z6797,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4447,Z7616,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1750,Z5151,Z1750,Z1750⟩,⟨Z2478,(R Z5841 u106 106),Z2478,Z2478⟩,⟨Z3382,Z6876,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,Z6950,(R u65 Z21 65)⟩,⟨(R Z988 u91 91),(R Z4495 u91 91),Z7644,(R Z988 u91 91)⟩,⟨Z1818,Z5185,Z1818,Z1818⟩,⟨(R u113 Z2516 113),Z5976,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3726,Z7091,(R u76 Z185 76)⟩,⟨Z1170,(R Z4656 u106 106),Z7733,Z1170⟩,⟨Z1948,(R Z5523 u91 91),Z1948,Z1948⟩,⟨Z2749,Z6380,Z2749,Z2749⟩⟩,⟨⟨(R u16 Z362 16),(R Z4002 u91 91),Z7337,(R u16 Z362 16)⟩,⟨Z1323,Z4821,Z7825,Z1323⟩,⟨Z2073,(R Z5632 u106 106),Z2073,Z2073⟩,⟨Z2882,Z6612,Z2882,Z2882⟩⟩,⟨⟨(R u76 Z595 76),Z4314,Z7544,(R u76 Z595 76)⟩,⟨(R u29 Z1501 29),Z5096,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2297 45),(R (R (R Z5737 u96 96) u106 106) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3179 u64 64),Z6819,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,Z6974,(R u1 Z38 1)⟩,⟨(R u20 Z1005 20),(R Z4530 u96 96),Z7664,(R u20 Z1005 20)⟩,⟨Z1834,Z5441,Z1834,Z1834⟩,⟨(R u113 Z2552 113),Z6052,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z275,Z3774,Z7138,Z275⟩,⟨Z1198,(R Z4691 u127 127),Z7752,Z1198⟩,⟨Z1974,(R Z5544 u106 106),Z1974,Z1974⟩,⟨Z2781,Z6440,Z2781,Z2781⟩⟩,⟨⟨Z389,Z4027,Z7490,Z389⟩,⟨Z1355,(R (R Z4842 u91 91) u106 106),(R Z7852 u64 64),Z1355⟩,⟨Z2159,(R (R Z5657 u91 91) u96 96),Z2159,Z2159⟩,⟨Z2942,Z6668,Z2942,Z2942⟩⟩,⟨⟨Z671,Z4362,Z7567,Z671⟩,⟨Z1553,(R Z5115 u91 91),Z1553,Z1553⟩,⟨Z2329,(R Z5768 u106 106),Z2329,Z2329⟩,⟨(R Z3233 u64 64),Z6840,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,Z7001,(R u65 Z71 65)⟩,⟨Z1107,Z4556,Z7685,Z1107⟩,⟨Z1856,Z5464,Z1856,Z1856⟩,⟨(R u49 Z2591 49),Z6136,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z295,Z3859,Z7209,Z295⟩,⟨Z1215,Z4753,(R Z7775 u64 64),Z1215⟩,⟨(R (R u103 Z2029 103) u111 111),Z5573,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u103 Z2829 103),Z6496,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4135,Z7507,(R u65 Z447 65)⟩,⟨Z1414,Z4862,Z1414,Z1414⟩,⟨Z2214,(R (R Z5687 u91 91) u106 106),Z2214,Z2214⟩,⟨(R u60 Z3005 60),Z6725,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 Z792 16),(R Z4418 u127 127),Z7591,(R u16 Z792 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5134 u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2365 109),(R Z5798 u106 106),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3326,Z6858,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3671,(R Z7026 u64 64),(R u65 Z118 65)⟩,⟨Z1138,(R Z4596 u106 106),Z7705,Z1138⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5498 u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2660,Z6237,Z2660,Z2660⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z3882,(R Z7282 u64 64),(R u103 (R u79 Z335 79) 103)⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z4802 u96 96),Z7801,(R (R Z1253 u84 84) u96 96)⟩,⟨(R Z2055 u39 39),(R (R Z5597 u91 91) u127 127),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2866 u64 64),Z6556,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z502,(R Z4163 u106 106),Z7524,Z502⟩,⟨(R u29 Z1474 29),Z4889,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2243,(R (R Z5710 u96 96) u106 106),Z2243,Z2243⟩,⟨(R u60 Z3062 60),Z6801,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u20 Z896 20),Z4454,(R Z7622 u64 64),(R u20 Z896 20)⟩,⟨Z1761,(R Z5156 u127 127),Z1761,Z1761⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z5846 u106 106) u127 127),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3399,(R Z6882 u64 64),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3510,(R Z6958 u64 64),(R u65 Z25 65)⟩,⟨(R u20 Z993 20),(R (R Z4510 u91 91) u127 127),Z7650,(R u20 Z993 20)⟩,⟨Z1822,(R Z5420 u96 96),Z1822,Z1822⟩,⟨(R u113 Z2521 113),Z5992,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3737,Z7105,(R u65 Z221 65)⟩,⟨Z1175,(R Z4667 u106 106),Z7738,Z1175⟩,⟨Z1956,(R Z5528 u91 91),Z1956,Z1956⟩,⟨Z2755,Z6396,Z2755,Z2755⟩⟩,⟨⟨(R u16 Z367 16),(R Z4007 u96 96),Z7344,(R u16 Z367 16)⟩,⟨Z1330,(R Z4826 u91 91),Z7834,Z1330⟩,⟨Z2082,Z5638,Z2082,Z2082⟩,⟨Z2886,(R Z6628 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u76 Z605 76),(R Z4327 u96 96),Z7548,(R u76 Z605 76)⟩,⟨(R u29 Z1505 29),(R Z5101 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2303 45),(R (R Z5742 u96 96) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3183,Z6823,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,Z6980,(R u1 Z42 1)⟩,⟨(R u20 Z1009 20),(R Z4535 u96 96),Z7668,(R u20 Z1009 20)⟩,⟨Z1838,(R (R Z5447 u91 91) u106 106),Z1838,Z1838⟩,⟨(R u113 Z2556 113),Z6068,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z282,Z3820,(R Z7151 u64 64),Z282⟩,⟨Z1203,Z4702,Z7757,Z1203⟩,⟨(R u103 Z2007 103),(R Z5550 u127 127),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2785,Z6456,Z2785,Z2785⟩⟩,⟨⟨Z398,Z4032,Z7495,Z398⟩,⟨Z1359,(R Z4847 u91 91),Z1359,Z1359⟩,⟨Z2189,(R (R (R Z5662 u91 91) u96 96) u127 127),Z2189,Z2189⟩,⟨(R u60 Z2959 60),Z6684,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z4374 u91 91),Z7572,(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1564 29),(R Z5120 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2333 45),(R (R Z5773 u106 106) u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3304,Z6845,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,Z7006,(R u1 Z90 1)⟩,⟨Z1116,Z4567,Z7689,Z1116⟩,⟨Z1860,(R Z5474 u106 106),Z1860,Z1860⟩,⟨(R u113 Z2605 113),Z6156,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z299,Z3864,Z7232,Z299⟩,⟨(R u20 Z1219 20),(R Z4757 u96 96),(R Z7781 u64 64),(R u20 Z1219 20)⟩,⟨Z2043,Z5579,Z2043,Z2043⟩,⟨Z2841,Z6512,Z2841,Z2841⟩⟩,⟨⟨Z476,(R Z4143 u91 91),Z7512,Z476⟩,⟨(R u60 Z1420 60),(R Z4867 u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2223,(R (R (R Z5692 u91 91) u106 106) u127 127),Z2223,Z2223⟩,⟨Z3018,Z6755,Z3018,Z3018⟩⟩,⟨⟨(R u16 (R (R Z799 u12 12) u15 15) 16),(R Z4427 u96 96),Z7599,(R u16 (R (R Z799 u12 12) u15 15) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5139 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2435,Z5803,Z2435,Z2435⟩,⟨Z3351,Z6863,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3679,(R Z7036 u64 64),(R u65 Z128 65)⟩,⟨Z1144,Z4604,(R Z7711 u64 64),Z1144⟩,⟨Z1924,Z5504,Z1924,Z1924⟩,⟨(R Z2677 u84 84),Z6256,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u79 Z343 79),Z3886,(R Z7292 u64 64),(R u79 Z343 79)⟩,⟨(R u29 Z1267 29),Z4807,Z7805,(R u29 Z1267 29)⟩,⟨(R u103 Z2059 103),(R Z5602 u96 96),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2870,Z6564,Z2870,Z2870⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4168,Z7531,(R (R Z534 u12 12) u15 15)⟩,⟨(R u93 Z1484 93),Z4894,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2248 60),(R Z5715 u96 96),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3072 60),Z6807,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4470 u91 91) u96 96),(R Z7631 u64 64),(R Z930 u84 84)⟩,⟨Z1774,Z5161,Z1774,Z1774⟩,⟨(R u49 Z2495 49),Z5855,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3422,Z6903,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3454,Z6909,(R u1 Z4 1)⟩,⟨Z936,(R Z4479 u91 91),Z7637,Z936⟩,⟨(R u103 Z1796 103),(R Z5176 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2509 113),(R Z5865 u127 127),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u20 Z153 20),Z3708,Z7084,(R u20 Z153 20)⟩,⟨Z1149,Z4616,Z7720,Z1149⟩,⟨Z1936,Z5515,Z1936,Z1936⟩,⟨(R u49 Z2682 49),Z6352,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z354,Z3990,Z7312,Z354⟩,⟨Z1309,Z4813,(R Z7811 u64 64),Z1309⟩,⟨(R u103 Z2064 103),(R Z5610 u106 106),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2875,Z6584,Z2875,Z2875⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4175,Z7537,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u93 Z1490 93),(R Z4903 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2259 60),(R Z5721 u96 96),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6812,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,Z6964,(R u65 Z30 65)⟩,⟨(R u20 Z998 20),(R Z4516 u96 96),Z7655,(R u20 Z998 20)⟩,⟨Z1827,Z5427,Z1827,Z1827⟩,⟨(R u49 Z2527 49),Z6012,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z261,Z3761,Z7121,Z261⟩,⟨Z1182,Z4675,Z7743,Z1182⟩,⟨Z1966,(R (R Z5535 u96 96) u106 106),Z1966,Z1966⟩,⟨Z2771,Z6412,Z2771,Z2771⟩⟩,⟨⟨Z372,Z4014,Z7360,Z372⟩,⟨Z1343,Z4833,(R Z7842 u64 64),Z1343⟩,⟨(R Z2133 u106 106),Z5645,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2892,Z6645,Z2892,Z2892⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4346,Z7554,(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1510 29),Z5106,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2314 109),(R (R Z5749 u96 96) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3201,Z6829,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,Z6992,(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),(R Z4547 u96 96),Z7676,(R u93 Z1070 93)⟩,⟨Z1849,(R Z5455 u96 96),Z1849,Z1849⟩,⟨(R u49 Z2578 49),Z6088,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z288,Z3827,Z7165,Z288⟩,⟨(R u20 Z1208 20),(R Z4708 u127 127),(R Z7767 u64 64),(R u20 Z1208 20)⟩,⟨(R u103 Z2016 103),(R Z5558 u127 127),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2805,Z6476,Z2805,Z2805⟩⟩,⟨⟨(R Z405 u80 80),Z4044,(R Z7500 u64 64),(R Z405 u80 80)⟩,⟨Z1380,(R Z4853 u96 96),Z1380,Z1380⟩,⟨Z2199,(R Z5670 u91 91),Z2199,Z2199⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z6705 u64 64),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z767 79),Z4384,Z7579,(R u79 Z767 79)⟩,⟨(R u16 Z1620 16),(R Z5126 u127 127),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u45 Z2338 45),Z5779,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R (R Z3315 u96 96) u124 124) u127 127),Z6850,(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R (R Z3315 u96 96) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,Z7013,(R u1 Z101 1)⟩,⟨Z1127,Z4583,(R Z7696 u64 64),Z1127⟩,⟨Z1865,(R Z5480 u127 127),Z1865,Z1865⟩,⟨(R u113 Z2616 113),Z6200,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3875,(R Z7256 u64 64),(R (R Z325 u15 15) u39 39)⟩,⟨Z1231,Z4763,Z7789,Z1231⟩,⟨Z2048,(R (R Z5587 u91 91) u96 96),Z2048,Z2048⟩,⟨Z2850,Z6528,Z2850,Z2850⟩⟩,⟨⟨(R Z485 u12 12),(R Z4148 u96 96),Z7517,(R Z485 u12 12)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z4874,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2235,(R Z5698 u91 91),Z2235,Z2235⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6793,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4442 u106 106),Z7610,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,(R Z5146 u96 96),Z1735,Z1735⟩,⟨Z2472,(R Z5816 u127 127),Z2472,Z2472⟩,⟨Z3373,Z6872,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3470,Z6946,(R u1 Z18 1)⟩,⟨(R (R Z984 u84 84) u91 91),(R Z4491 u91 91),Z7641,(R (R Z984 u84 84) u91 91)⟩,⟨(R u103 Z1809 103),Z5181,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2513 113),Z5960,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3718,Z7088,(R u76 Z176 76)⟩,⟨Z1161,(R Z4652 u106 106),Z7730,Z1161⟩,⟨Z1945,(R Z5520 u127 127),Z1945,Z1945⟩,⟨Z2734,Z6364,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z358 16),Z3998,Z7323,(R u16 Z358 16)⟩,⟨Z1316,Z4817,Z7818,Z1316⟩,⟨Z2070,Z5619,Z2070,Z2070⟩,⟨Z2879,(R Z6600 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u79 Z556 79),(R Z4186 u127 127),Z7541,(R u79 Z556 79)⟩,⟨(R u93 Z1497 93),(R Z5091 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u76 Z2277 76),(R (R Z5733 u96 96) u106 106),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6816,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3540,Z6971,Z35⟩,⟨(R u20 Z1002 20),(R (R Z4526 u96 96) u106 106),Z7661,(R u20 Z1002 20)⟩,⟨Z1831,(R Z5436 u106 106),Z1831,Z1831⟩,⟨(R u113 Z2549 113),(R Z6028 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z268,Z3765,Z7128,Z268⟩,⟨Z1195,Z4686,Z7748,Z1195⟩,⟨Z1971,(R Z5540 u96 96),Z1971,Z1971⟩,⟨Z2775,Z6428,Z2775,Z2775⟩⟩,⟨⟨Z382,(R Z4023 u106 106),Z7390,Z382⟩,⟨Z1349,(R (R Z4838 u91 91) u96 96),(R Z7847 u64 64),Z1349⟩,⟨Z2156,(R (R Z5653 u91 91) u96 96),Z2156,Z2156⟩,⟨(R u113 Z2927 113),Z6656,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4352,(R Z7560 u64 64),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1534 93),Z5111,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2323 109),Z5757,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3208,Z6837,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,Z6998,(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),(R (R Z4552 u96 96) u127 127),(R Z7681 u64 64),(R u93 Z1083 93)⟩,⟨Z1853,(R Z5460 u96 96),Z1853,Z1853⟩,⟨(R u49 Z2588 49),Z6120,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z292,Z3832,Z7205,Z292⟩,⟨(R u20 Z1212 20),(R Z4720 u127 127),Z7771,(R u20 Z1212 20)⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z5570 u106 106),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u103 Z2819 103),(R Z6489 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4130,Z7504,(R u65 Z440 65)⟩,⟨Z1384,(R (R Z4858 u96 96) u127 127),Z1384,Z1384⟩,⟨Z2210,(R Z5675 u91 91),Z2210,Z2210⟩,⟨(R Z2997 u106 106),Z6722,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4407,Z7586,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5131 u91 91) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2359 109),(R Z5788 u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3319,(R Z6855 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3653,Z7017,(R u65 Z115 65)⟩,⟨Z1134,(R Z4593 u106 106),Z7702,Z1134⟩,⟨Z1869,Z5494,Z1869,Z1869⟩,⟨(R u60 Z2645 60),Z6220,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u79 Z331 79),Z3879,Z7266,(R u79 Z331 79)⟩,⟨(R (R Z1249 u84 84) u96 96),Z4799,Z7797,(R (R Z1249 u84 84) u96 96)⟩,⟨(R Z2052 u39 39),(R Z5593 u91 91),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2859,Z6544,Z2859,Z2859⟩⟩,⟨⟨(R u76 Z496 76),Z4155,(R Z7521 u64 64),(R u76 Z496 76)⟩,⟨(R u29 Z1470 29),(R Z4885 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2240 u111 111),(R (R Z5704 u91 91) u127 127),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u60 Z3056 60),Z6798,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4450,Z7618,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,Z5152,Z1754,Z1754⟩,⟨(R Z2482 u111 111),(R (R Z5842 u106 106) u127 127),(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3385,(R Z6877 u64 64),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z6951,(R u65 Z22 65)⟩,⟨(R u20 Z990 20),(R Z4496 u91 91),Z7645,(R u20 Z990 20)⟩,⟨Z1819,(R Z5186 u127 127),Z1819,Z1819⟩,⟨(R u113 Z2517 113),Z5980,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3729,Z7092,(R Z190 u84 84)⟩,⟨Z1171,(R Z4658 u106 106),Z7734,Z1171⟩,⟨Z1949,(R (R Z5525 u91 91) u106 106),Z1949,Z1949⟩,⟨Z2750,Z6384,Z2750,Z2750⟩⟩,⟨⟨Z363,(R Z4003 u91 91),Z7341,Z363⟩,⟨Z1327,Z4822,Z7830,Z1327⟩,⟨Z2074,(R Z5633 u106 106),Z2074,Z2074⟩,⟨Z2883,Z6616,Z2883,Z2883⟩⟩,⟨⟨(R u76 Z599 76),Z4315,(R Z7545 u64 64),(R u76 Z599 76)⟩,⟨(R u29 Z1502 29),Z5097,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2298 45),(R Z5738 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3180 u64 64),Z6820,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,Z6975,(R u1 Z39 1)⟩,⟨(R u20 Z1006 20),(R Z4531 u96 96),Z7665,(R u20 Z1006 20)⟩,⟨Z1835,(R Z5442 u127 127),Z1835,Z1835⟩,⟨(R u113 Z2553 113),Z6056,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z276,Z3811,Z7139,Z276⟩,⟨Z1199,(R Z4692 u127 127),(R Z7753 u64 64),Z1199⟩,⟨Z1975,Z5545,Z1975,Z1975⟩,⟨Z2782,Z6444,Z2782,Z2782⟩⟩,⟨⟨Z391,Z4028,Z7492,Z391⟩,⟨Z1356,(R Z4843 u91 91),Z1356,Z1356⟩,⟨Z2160,(R (R Z5658 u91 91) u96 96),Z2160,Z2160⟩,⟨Z2946,(R Z6672 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z682 16),Z4363,Z7568,(R u16 Z682 16)⟩,⟨(R u29 Z1554 29),(R Z5116 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2330 45),(R Z5769 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3234 u64 64),Z6841,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3632,Z7002,Z87⟩,⟨Z1108,(R Z4563 u106 106),(R Z7686 u64 64),Z1108⟩,⟨Z1857,Z5468,Z1857,Z1857⟩,⟨(R u113 Z2602 113),Z6140,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z296,Z3860,Z7220,Z296⟩,⟨Z1216,Z4754,Z7776,Z1216⟩,⟨Z2030,Z5575,Z2030,Z2030⟩,⟨(R u103 Z2832 103),Z6500,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z455 u77 77),Z4136,Z7509,(R Z455 u77 77)⟩,⟨(R u20 Z1415 20),Z4863,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2215,(R (R Z5688 u91 91) u106 106),Z2215,Z2215⟩,⟨(R u60 Z3006 60),Z6729,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 Z793 16),(R Z4420 u127 127),Z7595,(R u16 Z793 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5136 u91 91),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2383 45),(R Z5800 u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3327,Z6860,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,Z7029,(R u65 Z125 65)⟩,⟨Z1140,Z4599,Z7706,Z1140⟩,⟨(R u109 Z1906 109),Z5499,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2666,Z6239,Z2666,Z2666⟩⟩,⟨⟨(R u103 Z336 103),Z3883,Z7285,(R u103 Z336 103)⟩,⟨Z1254,Z4803,(R Z7802 u64 64),Z1254⟩,⟨Z2056,(R Z5598 u96 96),Z2056,Z2056⟩,⟨Z2867,Z6560,Z2867,Z2867⟩⟩,⟨⟨(R Z510 u106 106),(R Z4164 u106 106),Z7525,(R Z510 u106 106)⟩,⟨(R u29 Z1475 29),Z4890,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2244,(R Z5711 u96 96),Z2244,Z2244⟩,⟨(R u60 Z3066 60),Z6803,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z926,Z4455,Z7625,Z926⟩,⟨(R Z1762 u106 106),(R Z5158 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z5849 u106 106) u127 127),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3412,(R Z6883 u64 64),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3512,Z6959,(R u65 Z26 65)⟩,⟨(R u20 Z994 20),(R (R Z4511 u91 91) u127 127),(R Z7651 u64 64),(R u20 Z994 20)⟩,⟨Z1823,Z5422,Z1823,Z1823⟩,⟨Z2522,Z5996,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z226 65),Z3739,Z7107,(R u65 Z226 65)⟩,⟨Z1177,(R Z4668 u106 106),Z7739,Z1177⟩,⟨Z1957,(R Z5530 u91 91),Z1957,Z1957⟩,⟨Z2757,(R Z6400 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u16 Z368 16),(R Z4008 u96 96),Z7345,(R u16 Z368 16)⟩,⟨Z1335,(R Z4827 u96 96),Z7835,Z1335⟩,⟨(R u45 Z2084 45),Z5639,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2887,Z6632,Z2887,Z2887⟩⟩,⟨⟨(R u76 Z606 76),(R Z4328 u96 96),Z7549,(R u76 Z606 76)⟩,⟨(R u29 Z1506 29),Z5102,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2305 45),(R Z5743 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3195,Z6825,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R Z6981 u64 64),(R u1 Z44 1)⟩,⟨(R u20 Z1010 20),(R Z4536 u96 96),Z7671,(R u20 Z1010 20)⟩,⟨Z1839,(R Z5448 u91 91),Z1839,Z1839⟩,⟨(R u113 Z2557 113),Z6072,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z284,Z3821,Z7152,Z284⟩,⟨Z1204,Z4703,(R Z7758 u64 64),Z1204⟩,⟨(R u103 Z2009 103),(R Z5552 u106 106),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2786,Z6460,Z2786,Z2786⟩⟩,⟨⟨(R Z400 u80 80),Z4034,Z7496,(R Z400 u80 80)⟩,⟨Z1368,(R (R Z4848 u91 91) u127 127),Z1368,Z1368⟩,⟨Z2191,(R (R Z5665 u91 91) u106 106),Z2191,Z2191⟩,⟨(R u60 Z2962 60),(R Z6688 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z4378 u96 96),Z7575,(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1566 29),Z5121,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2334 45),Z5774,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z6846,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R Z7008 u64 64),(R u1 Z91 1)⟩,⟨Z1117,Z4568,Z7690,Z1117⟩,⟨Z1861,Z5475,Z1861,Z1861⟩,⟨(R u113 Z2612 113),(R Z6168 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z3866,(R Z7237 u64 64),Z300⟩,⟨(R u20 Z1220 20),Z4758,Z7782,(R u20 Z1220 20)⟩,⟨Z2044,(R Z5580 u127 127),Z2044,Z2044⟩,⟨Z2843,Z6516,Z2843,Z2843⟩⟩,⟨⟨Z478,(R Z4144 u91 91),Z7513,Z478⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z4869 u106 106),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2224,(R Z5693 u91 91),Z2224,Z2224⟩,⟨(R (R Z3046 u124 124) u127 127),Z6769,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R (R Z800 u12 12) u15 15) 16),(R Z4428 u96 96),Z7603,(R u16 (R (R Z800 u12 12) u15 15) 16)⟩,⟨Z1712,(R (R Z5141 u96 96) u106 106),Z1712,Z1712⟩,⟨(R u16 Z2442 16),Z5807,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3352,Z6864,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3689,Z7039,(R u65 Z129 65)⟩,⟨Z1145,Z4606,Z7712,Z1145⟩,⟨Z1925,(R Z5508 u127 127),Z1925,Z1925⟩,⟨(R (R Z2678 u84 84) u124 124),Z6268,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3902,Z7307,(R u103 (R u79 Z344 79) 103)⟩,⟨(R u93 Z1286 93),Z4808,Z7806,(R u93 Z1286 93)⟩,⟨(R u103 Z2060 103),(R Z5603 u96 96),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2871,(R Z6568 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R Z536 u12 12),Z4170,Z7532,(R Z536 u12 12)⟩,⟨(R u93 Z1485 93),Z4896,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2250 60),(R (R Z5716 u96 96) u127 127),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6808,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4471 u91 91) u96 96),(R Z7632 u64 64),(R Z931 u84 84)⟩,⟨(R Z1787 u39 39),(R Z5164 u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2505 49),(R Z5856 u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3424,Z6904,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3455,Z6910,(R u1 Z5 1)⟩,⟨(R u20 Z941 20),(R (R Z4486 u91 91) u106 106),Z7638,(R u20 Z941 20)⟩,⟨(R u103 Z1797 103),(R (R Z5177 u106 106) u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2510 113),(R Z5868 u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u20 Z160 20),Z3710,Z7085,(R u20 Z160 20)⟩,⟨Z1154,(R Z4619 u127 127),Z7721,Z1154⟩,⟨Z1937,Z5516,Z1937,Z1937⟩,⟨(R u113 Z2708 113),Z6356,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3994,Z7313,(R u16 Z355 16)⟩,⟨Z1310,(R Z4814 u91 91),Z7815,Z1310⟩,⟨(R u103 Z2065 103),Z5612,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2876,Z6588,Z2876,Z2876⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4182,(R Z7538 u64 64),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u93 Z1492 93),Z5088,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2264 u12 12),(R Z5723 u96 96),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6813,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3533,Z6967,(R u65 Z31 65)⟩,⟨(R u20 Z999 20),(R Z4518 u96 96),Z7658,(R u20 Z999 20)⟩,⟨Z1828,(R Z5430 u127 127),Z1828,Z1828⟩,⟨(R u49 Z2528 49),Z6016,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z262,Z3762,Z7122,Z262⟩,⟨Z1183,Z4676,Z7745,Z1183⟩,⟨Z1967,(R Z5536 u96 96),Z1967,Z1967⟩,⟨Z2772,Z6416,Z2772,Z2772⟩⟩,⟨⟨(R u16 Z373 16),Z4015,Z7364,(R u16 Z373 16)⟩,⟨Z1344,Z4834,Z7844,Z1344⟩,⟨Z2150,(R Z5646 u127 127),Z2150,Z2150⟩,⟨Z2893,Z6648,Z2893,Z2893⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4347,Z7555,(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1531 93),(R Z5108 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2315 109),(R (R Z5752 u96 96) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3205,Z6830,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,Z6993,(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),(R Z4548 u96 96),(R Z7677 u64 64),(R u93 Z1076 93)⟩,⟨Z1850,(R (R Z5457 u96 96) u106 106),Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z6092,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z289,Z3828,(R Z7172 u64 64),Z289⟩,⟨Z1209,Z4714,(R Z7768 u64 64),Z1209⟩,⟨(R u103 Z2019 103),(R Z5566 u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2810 u39 39),Z6480,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z406,(R Z4046 u127 127),Z7501,Z406⟩,⟨Z1381,(R Z4854 u96 96),Z1381,Z1381⟩,⟨Z2204,(R (R Z5671 u91 91) u127 127),Z2204,Z2204⟩,⟨(R Z2994 u124 124),(R Z6708 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4402,Z7582,(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u16 Z1623 16),(R (R Z5127 u91 91) u96 96),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2339 45),Z5781,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3316 u96 96) u124 124),Z6851,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3649,Z7014,(R u1 Z102 1)⟩,⟨Z1128,Z4584,Z7697,Z1128⟩,⟨Z1866,(R Z5489 u106 106),Z1866,Z1866⟩,⟨(R u113 Z2617 113),Z6204,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3876,Z7258,(R u79 Z328 79)⟩,⟨Z1237,Z4764,(R Z7790 u64 64),Z1237⟩,⟨Z2049,(R Z5589 u91 91),Z2049,Z2049⟩,⟨Z2852,(R Z6532 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z486 76),Z4151,Z7518,(R u76 Z486 76)⟩,⟨(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124),(R Z4875 u127 127),(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124),(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124)⟩,⟨(R Z2236 u111 111),(R Z5700 u91 91),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3051 u91 91) u127 127),Z6794,(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4444 u106 106),(R Z7611 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,(R (R Z5147 u96 96) u127 127),Z1736,Z1736⟩,⟨Z2473,(R Z5838 u106 106),Z2473,Z2473⟩,⟨Z3375,(R Z6873 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3472,Z6947,(R u65 Z19 65)⟩,⟨(R Z985 u84 84),(R Z4492 u91 91),(R Z7642 u64 64),(R Z985 u84 84)⟩,⟨(R u103 Z1810 103),(R Z5182 u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2514 113),Z5964,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3719,Z7089,(R u76 Z178 76)⟩,⟨Z1167,(R Z4654 u106 106),(R Z7731 u64 64),Z1167⟩,⟨Z1946,(R (R Z5521 u91 91) u96 96),Z1946,Z1946⟩,⟨Z2743,Z6372,Z2743,Z2743⟩⟩,⟨⟨Z360,Z3999,Z7334,Z360⟩,⟨Z1321,(R Z4819 u106 106),Z7820,Z1321⟩,⟨Z2071,Z5620,Z2071,Z2071⟩,⟨Z2880,Z6604,Z2880,Z2880⟩⟩,⟨⟨(R u76 Z593 76),(R Z4187 u127 127),Z7542,(R u76 Z593 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5093,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u76 Z2286 76),(R (R Z5734 u96 96) u106 106),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6817 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3547,Z6972,(R u1 Z36 1)⟩,⟨(R u20 Z1003 20),(R (R Z4527 u96 96) u106 106),Z7662,(R u20 Z1003 20)⟩,⟨Z1832,Z5437,Z1832,Z1832⟩,⟨(R u113 Z2550 113),Z6032,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z269,Z3767,Z7130,Z269⟩,⟨Z1196,Z4687,Z7749,Z1196⟩,⟨Z1972,(R (R Z5541 u96 96) u127 127),Z1972,Z1972⟩,⟨Z2776,Z6432,Z2776,Z2776⟩⟩,⟨⟨Z385,(R Z4024 u106 106),(R Z7396 u64 64),Z385⟩,⟨Z1353,(R Z4839 u91 91),(R Z7848 u64 64),Z1353⟩,⟨Z2157,(R (R Z5654 u91 91) u96 96),Z2157,Z2157⟩,⟨(R u113 Z2928 113),Z6660,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4354,(R Z7563 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1535 93),Z5113,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2325 109),Z5759,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3209,(R Z6838 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3617,Z6999,(R u65 Z69 65)⟩,⟨Z1095,Z4553,Z7683,Z1095⟩,⟨Z1854,(R Z5462 u96 96),Z1854,Z1854⟩,⟨(R u49 Z2589 49),Z6124,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z293,Z3854,Z7207,Z293⟩,⟨(R u20 Z1213 20),(R Z4730 u127 127),Z7773,(R u20 Z1213 20)⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z5571 u106 106) u127 127),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2820,(R Z6491 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z441 65),Z4132,Z7505,(R u65 Z441 65)⟩,⟨Z1385,Z4859,Z1385,Z1385⟩,⟨Z2211,(R Z5678 u91 91),Z2211,Z2211⟩,⟨(R (R Z2998 u106 106) u124 124),Z6723,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4414,(R Z7587 u64 64),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5132 u91 91),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2363 109),(R Z5796 u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3320,Z6856,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3654,Z7020,(R u65 Z116 65)⟩,⟨Z1135,(R Z4594 u106 106),Z7703,Z1135⟩,⟨Z1870,Z5495,Z1870,Z1870⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6224,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R u103 Z333 103),Z3880,Z7272,(R u103 Z333 103)⟩,⟨(R Z1251 u96 96),Z4800,Z7798,(R Z1251 u96 96)⟩,⟨(R Z2053 u39 39),(R Z5594 u91 91),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2864 u64 64),Z6548,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u76 Z497 76),Z4156,Z7522,(R u76 Z497 76)⟩,⟨(R u29 Z1471 29),(R Z4887 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2241 u111 111),(R (R Z5707 u91 91) u127 127),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u60 Z3060 60),Z6799,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z883,Z4451,Z7619,Z883⟩,⟨(R Z1759 u106 106),Z5153,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z5843 u106 106),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3386,(R Z6880 u64 64),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,Z6952,(R u65 Z23 65)⟩,⟨(R u20 Z991 20),(R Z4498 u91 91),Z7646,(R u20 Z991 20)⟩,⟨Z1820,(R Z5189 u127 127),Z1820,Z1820⟩,⟨(R u113 Z2518 113),Z5984,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z194,Z3733,Z7093,Z194⟩,⟨Z1172,(R Z4659 u106 106),Z7735,Z1172⟩,⟨Z1950,(R Z5526 u91 91),Z1950,Z1950⟩,⟨Z2753,Z6388,Z2753,Z2753⟩⟩,⟨⟨(R u16 Z364 16),(R Z4004 u91 91),(R Z7342 u64 64),(R u16 Z364 16)⟩,⟨Z1328,Z4824,(R Z7832 u64 64),Z1328⟩,⟨Z2075,(R Z5634 u106 106),Z2075,Z2075⟩,⟨Z2884,Z6620,Z2884,Z2884⟩⟩,⟨⟨(R u76 Z600 76),Z4318,Z7546,(R u76 Z600 76)⟩,⟨(R u29 Z1503 29),Z5098,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2299 45),(R Z5739 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3181 u64 64),Z6821,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3570,Z6976,(R u1 Z40 1)⟩,⟨(R u20 Z1007 20),(R Z4532 u96 96),(R Z7666 u64 64),(R u20 Z1007 20)⟩,⟨Z1836,(R (R Z5443 u91 91) u96 96),Z1836,Z1836⟩,⟨(R u113 Z2554 113),Z6060,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z277,Z3813,(R Z7144 u64 64),Z277⟩,⟨Z1201,Z4694,Z7754,Z1201⟩,⟨Z1976,Z5546,Z1976,Z1976⟩,⟨Z2783,(R Z6448 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z392,Z4030,Z7493,Z392⟩,⟨Z1357,(R Z4844 u91 91),Z1357,Z1357⟩,⟨Z2161,(R (R Z5659 u91 91) u96 96),Z2161,Z2161⟩,⟨(R u60 Z2947 60),Z6676,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z696,(R Z4368 u127 127),Z7570,Z696⟩,⟨(R u29 Z1555 29),Z5117,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),(R Z5770 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3235 u64 64),Z6842,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z7003,Z88⟩,⟨Z1111,(R Z4564 u106 106),(R Z7687 u64 64),Z1111⟩,⟨Z1858,Z5471,Z1858,Z1858⟩,⟨(R u113 Z2603 113),Z6148,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z297,Z3861,Z7223,Z297⟩,⟨Z1217,Z4755,Z7777,Z1217⟩,⟨Z2041,(R Z5576 u127 127),Z2041,Z2041⟩,⟨(R Z2835 u127 127),Z6504,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z459,Z4138,Z7510,Z459⟩,⟨(R u60 Z1417 60),Z4864,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2217,(R (R Z5689 u91 91) u106 106),Z2217,Z2217⟩,⟨(R u60 Z3007 60),Z6741,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4422 u91 91),Z7597,(R u16 Z797 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5137 u91 91) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2385 45),(R (R Z5801 u106 106) u127 127),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3333,Z6861,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,Z7034,(R u65 Z126 65)⟩,⟨Z1142,Z4602,Z7709,Z1142⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5501,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2675 u124 124),Z6240,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3884,Z7290,(R u103 (R u79 Z341 79) 103)⟩,⟨(R u29 Z1255 29),Z4804,Z7803,(R u29 Z1255 29)⟩,⟨(R u103 Z2057 103),(R Z5599 u96 96),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2868,Z6561,Z2868,Z2868⟩⟩,⟨⟨Z512,Z4166,Z7528,Z512⟩,⟨(R u29 Z1477 29),Z4892,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2245 60),(R Z5712 u96 96),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3067 60),(R Z6805 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z927,Z4462,(R Z7626 u64 64),Z927⟩,⟨(R Z1763 u106 106),Z5159,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2490 49),(R (R Z5852 u106 106) u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3413,Z6887,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3527,Z6961,(R u65 Z27 65)⟩,⟨(R u20 Z995 20),(R (R Z4512 u91 91) u127 127),Z7652,(R u20 Z995 20)⟩,⟨Z1824,(R Z5424 u106 106),Z1824,Z1824⟩,⟨(R u49 Z2523 49),Z6000,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3756,Z7111,(R u65 Z227 65)⟩,⟨Z1179,(R (R Z4670 u106 106) u127 127),(R Z7740 u64 64),Z1179⟩,⟨Z1960,(R (R Z5531 u91 91) u127 127),Z1960,Z1960⟩,⟨Z2762,Z6404,Z2762,Z2762⟩⟩,⟨⟨Z369,Z4009,Z7346,Z369⟩,⟨Z1336,Z4829,(R Z7836 u64 64),Z1336⟩,⟨(R u109 Z2121 109),Z5641,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2889,Z6636,Z2889,Z2889⟩⟩,⟨⟨(R u76 Z607 76),Z4334,Z7550,(R u76 Z607 76)⟩,⟨(R u29 Z1507 29),(R Z5103 u91 91),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2306 45),(R Z5745 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3196,Z6826,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,Z6986,(R u1 Z45 1)⟩,⟨(R u20 Z1014 20),(R Z4538 u96 96),(R Z7672 u64 64),(R u20 Z1014 20)⟩,⟨Z1846,(R Z5449 u91 91),Z1846,Z1846⟩,⟨(R u113 Z2558 113),Z6076,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z285,Z3823,Z7155,Z285⟩,⟨Z1205,Z4704,Z7761,Z1205⟩,⟨(R u103 Z2010 103),Z5554,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2787,Z6464,Z2787,Z2787⟩⟩,⟨⟨(R Z401 u80 80),Z4035,Z7497,(R Z401 u80 80)⟩,⟨Z1369,(R Z4849 u96 96),Z1369,Z1369⟩,⟨Z2194,(R Z5666 u91 91),Z2194,Z2194⟩,⟨Z2965,Z6692,Z2965,Z2965⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z4379 u96 96),Z7576,(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1568 29),Z5122,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2335 45),Z5775,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u127 127),(R Z6847 u64 64),(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R (R Z3312 u96 96) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,Z7009,(R u1 Z92 1)⟩,⟨Z1119,Z4572,Z7691,Z1119⟩,⟨Z1862,Z5476,Z1862,Z1862⟩,⟨(R u113 Z2613 113),Z6184,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3868,Z7248,(R Z321 u15 15)⟩,⟨Z1221,Z4759,Z7784,Z1221⟩,⟨Z2045,Z5582,Z2045,Z2045⟩,⟨Z2844,Z6520,Z2844,Z2844⟩⟩,⟨⟨Z479,(R Z4145 u96 96),Z7514,Z479⟩,⟨(R u20 Z1424 20),Z4870,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2225,(R Z5694 u91 91),Z2225,Z2225⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),Z6770,(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R Z801 u15 15) 16),Z4432,(R Z7604 u64 64),(R u16 (R Z801 u15 15) 16)⟩,⟨Z1723,(R Z5142 u96 96),Z1723,Z1723⟩,⟨(R u16 Z2444 16),Z5809,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3353,(R Z6868 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3690,Z7054,(R u65 Z130 65)⟩,⟨Z1146,Z4607,Z7715,Z1146⟩,⟨Z1927,(R Z5509 u91 91),Z1927,Z1927⟩,⟨(R (R Z2679 u84 84) u124 124),Z6272,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u103 Z345 103),Z3978,Z7308,(R u103 Z345 103)⟩,⟨(R u93 Z1287 93),Z4809,(R Z7807 u64 64),(R u93 Z1287 93)⟩,⟨(R u103 Z2061 103),(R Z5604 u96 96),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2872,Z6572,Z2872,Z2872⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4171,Z7533,(R (R Z537 u12 12) u15 15)⟩,⟨(R u93 Z1486 93),(R Z4897 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2253,(R (R Z5718 u96 96) u106 106),Z2253,Z2253⟩,⟨(R (R u60 Z3074 60) u64 64),Z6809,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4472 u91 91) u96 96),Z7633,(R Z932 u84 84)⟩,⟨(R Z1788 u39 39),(R Z5172 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2506 113),(R Z5859 u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3427,Z6905,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3456,Z6914,(R u1 Z12 1)⟩,⟨Z962,(R (R Z4487 u91 91) u106 106),Z7639,Z962⟩,⟨Z1799,Z5178,Z1799,Z1799⟩,⟨(R u113 Z2511 113),(R Z5871 u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3715,Z7086,(R Z163 u12 12)⟩,⟨Z1155,(R Z4650 u106 106),(R Z7722 u64 64),Z1155⟩,⟨Z1940,Z5517,Z1940,Z1940⟩,⟨(R u113 Z2713 113),Z6359,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z356,Z3995,Z7314,Z356⟩,⟨Z1311,(R Z4815 u96 96),(R Z7816 u64 64),Z1311⟩,⟨(R u103 Z2066 103),(R Z5616 u127 127),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2877,Z6592,Z2877,Z2877⟩⟩,⟨⟨(R u76 Z547 76),Z4183,Z7539,(R u76 Z547 76)⟩,⟨(R u93 Z1493 93),Z5089,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2273,(R (R Z5724 u96 96) u127 127),Z2273,Z2273⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6814,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3534,Z6969,(R u65 Z32 65)⟩,⟨(R u20 Z1000 20),(R Z4519 u96 96),(R Z7659 u64 64),(R u20 Z1000 20)⟩,⟨Z1829,(R Z5432 u96 96),Z1829,Z1829⟩,⟨(R u49 Z2530 49),Z6020,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z263,Z3763,Z7125,Z263⟩,⟨Z1184,Z4679,Z7746,Z1184⟩,⟨Z1968,(R Z5537 u96 96),Z1968,Z1968⟩,⟨Z2773,Z6420,Z2773,Z2773⟩⟩,⟨⟨Z376,Z4016,Z7371,Z376⟩,⟨Z1347,Z4836,(R Z7845 u64 64),Z1347⟩,⟨Z2151,(R Z5649 u127 127),Z2151,Z2151⟩,⟨(R u49 Z2895 49),(R Z6652 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z615 76),Z4350,(R Z7556 u64 64),(R u76 Z615 76)⟩,⟨(R u93 Z1532 93),Z5109,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2316 109),(R Z5754 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3206,Z6833,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,Z6994,(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),(R (R Z4550 u96 96) u127 127),Z7678,(R u93 Z1077 93)⟩,⟨Z1851,(R Z5458 u96 96),Z1851,Z1851⟩,⟨(R u49 Z2586 49),Z6096,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z290,Z3830,Z7202,Z290⟩,⟨Z1210,Z4715,Z7769,Z1210⟩,⟨(R u103 Z2022 103),(R Z5567 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2816 103),Z6484,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4047 u127 127),Z7502,(R u1 Z408 1)⟩,⟨Z1382,(R Z4855 u96 96),Z1382,Z1382⟩,⟨Z2207,(R (R Z5673 u91 91) u106 106),Z2207,Z2207⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z6712 u64 64),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4403,Z7583,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R Z1628 u64 64),(R Z5128 u91 91),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2357 109),(R Z5782 u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3317,Z6853,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R Z7015 u64 64),(R u1 Z103 1)⟩,⟨Z1132,(R Z4587 u127 127),Z7698,Z1132⟩,⟨Z1867,(R Z5490 u106 106),Z1867,Z1867⟩,⟨Z2626,Z6208,Z2626,Z2626⟩⟩,⟨⟨Z329,Z3877,Z7259,Z329⟩,⟨Z1243,Z4766,(R Z7795 u64 64),Z1243⟩,⟨Z2050,(R (R Z5591 u91 91) u106 106),Z2050,Z2050⟩,⟨Z2853,Z6536,Z2853,Z2853⟩⟩,⟨⟨(R u76 Z488 76),Z4152,Z7519,(R u76 Z488 76)⟩,⟨(R u29 Z1468 29),(R Z4883 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2237 u111 111),(R (R Z5701 u91 91) u127 127),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u60 Z3054 60),Z6795,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4446,Z7612,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,(R Z5150 u106 106),Z1737,Z1737⟩,⟨Z2475,(R Z5839 u106 106),Z2475,Z2475⟩,⟨Z3376,Z6875,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,Z6948,(R u65 Z20 65)⟩,⟨(R (R Z986 u84 84) u91 91),(R Z4494 u91 91),Z7643,(R (R Z986 u84 84) u91 91)⟩,⟨Z1815,Z5183,Z1815,Z1815⟩,⟨(R u113 Z2515 113),Z5968,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3722,Z7090,(R u76 Z182 76)⟩,⟨Z1169,(R Z4655 u106 106),(R Z7732 u64 64),Z1169⟩,⟨Z1947,(R Z5522 u91 91),Z1947,Z1947⟩,⟨Z2748,Z6376,Z2748,Z2748⟩⟩,⟨⟨(R u16 Z361 16),Z4000,Z7336,(R u16 Z361 16)⟩,⟨Z1322,Z4820,Z7821,Z1322⟩,⟨Z2072,(R Z5624 u127 127),Z2072,Z2072⟩,⟨Z2881,Z6608,Z2881,Z2881⟩⟩,⟨⟨(R u76 Z594 76),(R Z4188 u127 127),Z7543,(R u76 Z594 76)⟩,⟨Z1500,(R Z5095 u106 106),Z1500,Z1500⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5736 u96 96) u106 106),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3158,Z6818,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3563,Z6973,(R u1 Z37 1)⟩,⟨(R u20 Z1004 20),(R (R Z4528 u96 96) u106 106),Z7663,(R u20 Z1004 20)⟩,⟨Z1833,Z5438,Z1833,Z1833⟩,⟨(R u113 Z2551 113),Z6036,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z270,Z3773,Z7131,Z270⟩,⟨Z1197,(R Z4690 u127 127),Z7751,Z1197⟩,⟨Z1973,Z5542,Z1973,Z1973⟩,⟨Z2780,Z6436,Z2780,Z2780⟩⟩,⟨⟨Z386,Z4026,Z7489,Z386⟩,⟨Z1354,(R Z4840 u91 91),(R Z7850 u64 64),Z1354⟩,⟨Z2158,(R (R (R Z5656 u91 91) u96 96) u106 106),Z2158,Z2158⟩,⟨(R u113 Z2933 113),Z6664,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4355,(R Z7566 u64 64),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1536 93),(R Z5114 u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z5760 u127 127),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R Z3232 u64 64),Z6839,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R Z7000 u64 64),(R u65 Z70 65)⟩,⟨Z1101,Z4555,(R Z7684 u64 64),Z1101⟩,⟨Z1855,(R (R Z5463 u96 96) u127 127),Z1855,Z1855⟩,⟨(R u49 Z2590 49),Z6128,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z294,Z3858,Z7208,Z294⟩,⟨(R u20 Z1214 20),(R Z4731 u127 127),Z7774,(R u20 Z1214 20)⟩,⟨(R (R u103 Z2028 103) u111 111),Z5572,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u103 Z2823 103),(R Z6492 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4134,Z7506,(R u65 Z446 65)⟩,⟨Z1413,(R Z4861 u106 106),Z1413,Z1413⟩,⟨Z2212,(R (R Z5679 u91 91) u127 127),Z2212,Z2212⟩,⟨Z2999,Z6724,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z791 16),Z4415,Z7590,(R u16 Z791 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5133 u91 91),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2364 109),(R Z5797 u106 106),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3323,Z6857,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3660,Z7025,(R u65 Z117 65)⟩,⟨Z1137,(R Z4595 u106 106),(R Z7704 u64 64),Z1137⟩,⟨Z1871,Z5497,Z1871,Z1871⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z6232 u64 64),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R u79 Z334 79),Z3881,Z7276,(R u79 Z334 79)⟩,⟨(R (R Z1252 u84 84) u96 96),(R Z4801 u91 91),Z7800,(R (R Z1252 u84 84) u96 96)⟩,⟨(R Z2054 u39 39),(R Z5596 u91 91),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R Z2865 u64 64),Z6552,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4162 u106 106),Z7523,(R u76 Z499 76)⟩,⟨(R u29 Z1473 29),(R (R Z4888 u106 106) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2242,(R Z5708 u96 96),Z2242,Z2242⟩,⟨(R u60 Z3061 60),Z6800,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u20 Z894 20),Z4452,Z7621,(R u20 Z894 20)⟩,⟨(R Z1760 u106 106),Z5155,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z5845 u106 106),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3390,Z6881,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3508,Z6953,(R u65 Z24 65)⟩,⟨(R u20 Z992 20),(R Z4507 u91 91),Z7649,(R u20 Z992 20)⟩,⟨Z1821,(R Z5192 u127 127),Z1821,Z1821⟩,⟨(R u113 Z2519 113),Z5988,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3735,(R Z7094 u64 64),(R u1 Z195 1)⟩,⟨Z1173,(R Z4666 u106 106),Z7736,Z1173⟩,⟨Z1954,(R Z5527 u91 91),Z1954,Z1954⟩,⟨Z2754,Z6392,Z2754,Z2754⟩⟩,⟨⟨Z366,(R Z4006 u96 96),Z7343,Z366⟩,⟨Z1329,(R Z4825 u127 127),Z7833,Z1329⟩,⟨Z2076,(R (R Z5637 u106 106) u127 127),Z2076,Z2076⟩,⟨Z2885,Z6624,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z601 76),(R Z4326 u96 96),Z7547,(R u76 Z601 76)⟩,⟨(R u29 Z1504 29),Z5100,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2301 45),(R Z5741 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3182 u64 64),Z6822,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,Z6977,(R u1 Z41 1)⟩,⟨(R u20 Z1008 20),(R Z4534 u96 96),Z7667,(R u20 Z1008 20)⟩,⟨Z1837,(R Z5445 u91 91),Z1837,Z1837⟩,⟨(R u113 Z2555 113),Z6064,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z281,Z3816,Z7150,Z281⟩,⟨(R u20 Z1202 20),Z4696,Z7756,(R u20 Z1202 20)⟩,⟨(R u103 Z2004 103),Z5549,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2784,Z6452,Z2784,Z2784⟩⟩,⟨⟨Z395,Z4031,Z7494,Z395⟩,⟨Z1358,(R Z4845 u91 91),Z1358,Z1358⟩,⟨Z2162,(R (R Z5661 u91 91) u96 96),Z2162,Z2162⟩,⟨(R u60 Z2958 60),Z6680,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z715,Z4370,Z7571,Z715⟩,⟨(R u29 Z1557 29),Z5118,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2332 45),(R Z5772 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3237,Z6843,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,Z7004,(R u1 Z89 1)⟩,⟨Z1114,Z4566,Z7688,Z1114⟩,⟨Z1859,(R Z5472 u127 127),Z1859,Z1859⟩,⟨(R u113 Z2604 113),Z6152,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z298,Z3863,Z7227,Z298⟩,⟨(R u20 Z1218 20),(R Z4756 u91 91),Z7778,(R u20 Z1218 20)⟩,⟨Z2042,Z5577,Z2042,Z2042⟩,⟨Z2840,Z6508,Z2840,Z2840⟩⟩,⟨⟨Z465,(R Z4142 u91 91),(R Z7511 u64 64),Z465⟩,⟨(R u20 Z1418 20),Z4866,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2219,(R (R Z5691 u91 91) u106 106),Z2219,Z2219⟩,⟨(R u60 Z3009 60),Z6746,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 (R (R Z798 u12 12) u15 15) 16),(R Z4426 u96 96),Z7598,(R u16 (R (R Z798 u12 12) u15 15) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5138 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2394 45),Z5802,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3339,(R Z6862 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3677,(R Z7035 u64 64),(R u65 Z127 65)⟩,⟨Z1143,Z4603,Z7710,Z1143⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5502 u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6248,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u103 Z342 103),Z3885,(R Z7291 u64 64),(R u103 Z342 103)⟩,⟨(R u29 Z1266 29),(R Z4806 u106 106),Z7804,(R u29 Z1266 29)⟩,⟨(R u103 Z2058 103),(R (R Z5601 u96 96) u106 106),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2869,Z6563,Z2869,Z2869⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4167,Z7529,(R (R Z533 u12 12) u15 15)⟩,⟨(R u29 Z1483 29),(R Z4893 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2247,(R Z5713 u96 96),Z2247,Z2247⟩,⟨(R u60 Z3068 60),Z6806,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z929,Z4464,(R Z7629 u64 64),Z929⟩,⟨Z1765,Z5160,Z1765,Z1765⟩,⟨(R u49 Z2494 49),Z5853,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3417,(R Z6900 u64 64),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3528,Z6962,(R u65 Z28 65)⟩,⟨(R u20 Z996 20),(R Z4514 u96 96),Z7653,(R u20 Z996 20)⟩,⟨Z1825,Z5425,Z1825,Z1825⟩,⟨(R u49 Z2524 49),Z6004,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3758,Z7116,(R Z244 u77 77)⟩,⟨Z1180,(R (R Z4671 u106 106) u127 127),Z7741,Z1180⟩,⟨Z1962,(R Z5532 u96 96),Z1962,Z1962⟩,⟨Z2763,Z6405,Z2763,Z2763⟩⟩,⟨⟨(R u16 Z370 16),Z4011,Z7351,(R u16 Z370 16)⟩,⟨Z1337,(R Z4831 u106 106),Z7840,Z1337⟩,⟨(R u109 Z2122 109),(R Z5642 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2890,Z6640,Z2890,Z2890⟩⟩,⟨⟨(R u76 Z611 76),Z4335,Z7552,(R u76 Z611 76)⟩,⟨(R u29 Z1508 29),(R Z5104 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2310 45),(R (R Z5746 u96 96) u127 127),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3198,Z6827,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3594,Z6989,(R u65 Z62 65)⟩,⟨(R u20 Z1015 20),(R Z4539 u96 96),Z7673,(R u20 Z1015 20)⟩,⟨Z1847,(R (R Z5453 u91 91) u127 127),Z1847,Z1847⟩,⟨Z2575,Z6080,Z2575,Z2575⟩⟩,⟨⟨Z286,Z3825,Z7156,Z286⟩,⟨(R u20 Z1206 20),(R Z4706 u127 127),(R Z7762 u64 64),(R u20 Z1206 20)⟩,⟨(R u103 Z2013 103),Z5555,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2796,Z6468,Z2796,Z2796⟩⟩,⟨⟨(R Z403 u80 80),Z4042,Z7498,(R Z403 u80 80)⟩,⟨Z1370,(R Z4850 u96 96),Z1370,Z1370⟩,⟨Z2197,(R Z5667 u91 91),Z2197,Z2197⟩,⟨Z2979,Z6696,Z2979,Z2979⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z4380 u96 96),(R Z7577 u64 64),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5123,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2336 45),Z5777,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),Z6848,(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3644,Z7010,(R u1 Z99 1)⟩,⟨Z1122,Z4575,Z7694,Z1122⟩,⟨Z1863,Z5477,Z1863,Z1863⟩,⟨(R u113 Z2614 113),Z6188,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3873,Z7250,(R (R Z322 u15 15) u39 39)⟩,⟨Z1225,(R Z4761 u106 106),Z7785,Z1225⟩,⟨Z2046,(R Z5583 u127 127),Z2046,Z2046⟩,⟨Z2846,Z6524,Z2846,Z2846⟩⟩,⟨⟨(R Z481 u12 12),(R Z4146 u96 96),Z7515,(R Z481 u12 12)⟩,⟨(R u60 Z1426 60),Z4871,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2229,(R Z5696 u91 91),Z2229,Z2229⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),Z6771,(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R (R Z802 u12 12) u15 15) 16),Z4434,Z7605,(R u16 (R (R Z802 u12 12) u15 15) 16)⟩,⟨Z1733,(R Z5143 u96 96),Z1733,Z1733⟩,⟨(R u16 Z2453 16),(R Z5810 u127 127),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3359,Z6869,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3691,Z7082,Z141⟩,⟨Z1147,Z4608,Z7716,Z1147⟩,⟨Z1930,(R Z5510 u96 96),Z1930,Z1930⟩,⟨(R (R Z2680 u84 84) u124 124),Z6284,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3979,Z7309,(R u103 (R u79 Z346 79) 103)⟩,⟨(R Z1304 u91 91),Z4811,Z7808,(R Z1304 u91 91)⟩,⟨(R u103 Z2062 103),(R Z5606 u96 96),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2873,Z6576,Z2873,Z2873⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4172,Z7534,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u93 Z1488 93),Z4899,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2254 60),(R Z5719 u96 96),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6810,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4474 u91 91),Z7634,(R Z933 u84 84)⟩,⟨Z1789,(R Z5173 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2507 113),(R Z5862 u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3451,Z6907,Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37580 ok37580)
