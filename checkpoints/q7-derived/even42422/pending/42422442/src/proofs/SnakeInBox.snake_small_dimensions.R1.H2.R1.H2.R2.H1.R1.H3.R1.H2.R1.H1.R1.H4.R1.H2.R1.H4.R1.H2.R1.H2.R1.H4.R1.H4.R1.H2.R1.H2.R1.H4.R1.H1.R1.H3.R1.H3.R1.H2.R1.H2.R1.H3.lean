import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s38213 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211569) (lf 1153051256509267982) (lf 57349)) (node (lf 59926403915789) (lf 1117015863829921888) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044945627757707400) (lf 9371846809433940754486) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104396091565) (lf 1130538756467507222) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1122313) (lf 3178861) (lf 1153055655092715542) (lf 1122313)) (node (lf 101716973740197) (lf 112160789856286) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 123158724870216) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880275) (lf 135250333057072) (lf 16577880275) (lf 16577880275))) (node (node (lf 172037) (lf 900814494413422636) (lf 130849266335792) (lf 172037)) (node (lf 1564851) (lf 9298059827641410191404) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 9372063005305799114848) (lf 1843297) (lf 1843297)) (node (lf 136905775554745) (lf 1062977065811017832) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1466531) (lf 12885450816) (lf 8781713156148537688168) (lf 1466531)) (node (lf 565315) (lf 138550143057966) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1130538755796418572) (lf 6912794663) (lf 6912794663)) (node (lf 141303956250817) (lf 9002893888271801679880) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1597575) (lf 3375425) (lf 1098959680723877908) (lf 1597575)) (node (lf 26941189349391) (lf 7895981169550786134046) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947140) (lf 8855446061760190873654) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110621361578709332567834670) (lf 1062939682415673380) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1155085) (lf 3342711) (lf 1107986674409717796) (lf 1155085)) (node (lf 9002857885867424645268) (lf 9298122870339612098590) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1549304248956272712) (lf 9372081006510169096264) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 139104664461493) (lf 134152767889524) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832447049751) (lf 810743601377476654) (lf 1062957276547874884) (lf 47832447049751)) (node (lf 4094074925) (lf 9150548925446248644652) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 1130494775062216712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1040507) (lf 1130537662861443182) (lf 1040507) (lf 1040507))) (node (node (lf 1368103) (lf 13422362691) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 7896026217641687826484) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282160193960349040712) (lf 1130531059349127182) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3547567) (lf 828744804203675660) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 1044916484390387732) (lf 9463472261)) (node (lf 105015105872015) (lf 9371729702649489375262) (lf 105015105872015) (lf 105015105872015)) (node (lf 13624729743) (lf 7896125303430559924288) (lf 13624729743) (lf 13624729743)) (node (lf 16040911023) (lf 891803996086911014) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961448981879698046982) (lf 3506559) (lf 91264834207782) (lf 9961448981879698046982)) (node (lf 135802102669463) (lf 7895990184446622285868) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056403) (lf 9298276018015710412876) (lf 2056403) (lf 2056403)) (node (lf 69826975162423) (lf 1130534361507938372) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 188425) (lf 1135002774548742190) (lf 140753864425588) (lf 188425)) (node (lf 4362592287) (lf 8264952088618760306734) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 1130534357481406472) (lf 1876069) (lf 1876069)) (node (lf 9335178535360133824700) (lf 666607517010395144) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416508069) (lf 963882476215304259) (lf 12416508069) (lf 12416508069)) (node (lf 127008023060679) (lf 112162266251316) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712081641) (lf 137998641790996) (lf 16712081641) (lf 16712081641)) (node (lf 3391773) (lf 882782498147827724) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543626759) (lf 3375457) (lf 101165136740374) (lf 1543626759)) (node (lf 3691421747) (lf 9371765731446508404766) (lf 3691421747) (lf 3691421747)) (node (lf 1513262256791060552) (lf 9371909865326282195008) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 132507192107241) (lf 12349038640) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9597722761) (lf 10940039198) (lf 12348686384) (lf 9597722761)) (node (lf 16711622839) (lf 7896026213243641315372) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 139654620758136) (lf 1826911) (lf 1826911)) (node (lf 140204310323383) (lf 1130537660177088582) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12819095703) (lf 1144013269854871604) (lf 1044943972181082182) (lf 12819095703)) (node (lf 17114325167) (lf 7527172397661583638574) (lf 17114325167) (lf 17114325167)) (node (lf 15906676933) (lf 138001058463756) (lf 15906676933) (lf 15906676933)) (node (lf 141304359002353) (lf 882780298319101960) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 3154485291) (lf 16107462768) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 9298167918430513791028) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930637) (lf 747682760361295894) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162407) (lf 1153012773601722382) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 90119) (lf 3391797) (lf 675621313334919188) (lf 90119)) (node (lf 130303739125925) (lf 1135039058432458864) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679563) (lf 9371864823832450269238) (lf 1679563) (lf 1679563)) (node (lf 130307497500845) (lf 90170355744804) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13490004103) (lf 3162479) (lf 101166076002340) (lf 13490004103)) (node (lf 103916265447573) (lf 9150503881753393463326) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553951382) (lf 139651399532616) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727597867123) (lf 107764488822852) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12080816274) (lf 918828887084392492) (lf 1071984262045827120) (lf 12080816274)) (node (lf 1466539) (lf 8265060173910305767468) (lf 1466539) (lf 1466539)) (node (lf 17248821469) (lf 9372081028500401651824) (lf 17248821469) (lf 17248821469)) (node (lf 141303956283625) (lf 1099005862830047336) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10773348927598900822020) (lf 1080969474624847936) (lf 9076870070726705397868) (lf 10773348927598900822020)) (node (lf 1614019) (lf 9298122879135705120814) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 738675560569667598) (lf 15638257831) (lf 15638257831)) (node (lf 9482770506746634698944) (lf 9002902895471056437256) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 1062950677062189076) (lf 7158066364012550996100)) (node (lf 61026184060943) (lf 9297933719155262193694) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871749) (lf 9150666024534118629430) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090799) (lf 1098968479434702884) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5167489029) (lf 3375485) (lf 8707755005684329529380) (lf 5167489029)) (node (lf 65424633159703) (lf 9298167906335885885470) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007711) (lf 136353133035596) (lf 1007711) (lf 1007711)) (node (lf 1117027414004498612) (lf 17181376667) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 100615985488007) (lf 900815587818102830) (lf 140750777417798) (lf 100615985488007)) (node (lf 8389107757) (lf 9150593961442522431532) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 138001058430984) (lf 1876163) (lf 1876163)) (node (lf 2056427) (lf 140754334629998) (lf 2056427) (lf 2056427))) (node (node (lf 10847144912193109418018) (lf 1080973869248479299) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412634141899923931268) (lf 105565196386356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803303) (lf 1130534357884059662) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227913) (lf 7305649320498383061004) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 9076861015148939018260) (lf 10000375941)) (node (lf 1071961176664260774) (lf 7896017198347805163550) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040648847) (lf 9298077853035035983936) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946281) (lf 1044926383417786406) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222795) (lf 774708756708950046) (lf 1098979475289178150) (lf 11745222795)) (node (lf 135801968320663) (lf 9297942734051098345516) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956932425629850) (lf 131955757547606) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775538391) (lf 1130538759554515012) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1269907) (lf 864790095440904244) (lf 9002902928456405270596) (lf 1269907)) (node (lf 8523341879) (lf 7896026214343152943150) (lf 8523341879) (lf 8523341879)) (node (lf 7047258149) (lf 1130538755527983112) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544365527102) (lf 675614714117668872) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15637880999) (lf 1080976073842098252) (lf 15637880999) (lf 15637880999)) (node (lf 1646665) (lf 117659824472116) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 882790749048438804) (lf 1925227) (lf 1925227)) (node (lf 3522845) (lf 1044912086343876620) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764917767) (lf 3539297) (lf 8560172038198548529174) (lf 4764917767)) (node (lf 16308936883) (lf 8265006123018195828766) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078755400) (lf 9371954901322555981888) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1153054011731837160) (lf 108862053597232) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9530605704) (lf 1116982328389730334) (lf 135252279214128) (lf 9530605704)) (node (lf 16711688377) (lf 9371765739143089799212) (lf 16711688377) (lf 16711688377)) (node (lf 8523604055) (lf 9298167937122211463254) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968363702) (lf 140754334302278) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1581215) (lf 918834390481076278) (lf 140750776565830) (lf 1581215)) (node (lf 1441187619047702576) (lf 9298059828740921819182) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15369543845) (lf 1130512367516958732) (lf 15369543845) (lf 15369543845)) (node (lf 141304358969569) (lf 1098953083654111240) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 15772000427) (lf 16912769148) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 7379562420672666271798) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 101165472858134) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309863) (lf 882806691564388366) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 738671708118220820) (lf 1106053)) (node (lf 846771849111306380) (lf 1144050655733727352) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663115) (lf 136351656640566) (lf 1663115) (lf 1663115)) (node (lf 8855504637150434525356) (lf 882795697320525860) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1138699) (lf 3408241) (lf 1044925280483147812) (lf 1138699)) (node (lf 134702591025301) (lf 123155906297886) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120967255) (lf 9150593976835685220424) (lf 8120967255) (lf 8120967255)) (node (lf 13724936103172250681444) (lf 12349300816) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1237015) (lf 963864889196724268) (lf 140753326932016) (lf 1237015)) (node (lf 2056363) (lf 117659287601196) (lf 2056363) (lf 2056363)) (node (lf 942181) (lf 698134917183275016) (lf 942181) (lf 942181)) (node (lf 1153058410315284712) (lf 140754334580840) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12148056197) (lf 1135012670153392192) (lf 12148056197) (lf 12148056197)) (node (lf 1613893) (lf 9371954891426951331886) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 138001058480142) (lf 16577781959) (lf 16577781959)) (node (lf 3187075) (lf 1098953083654373384) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 7305793440084505690132) (lf 2483101701)) (node (lf 34637770711055) (lf 7379481342685233922078) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 9372080996614564446262) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114734831) (lf 140748495478820) (lf 17114734831) (lf 17114734831))) (node (node (lf 13758472331) (lf 3473789) (lf 1098968476817162276) (lf 13758472331)) (node (lf 11437512780695877238806) (lf 9372026940224896368670) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810635) (lf 9150548943038434689100) (lf 1810635) (lf 1810635)) (node (lf 69827109511283) (lf 1130512371275055172) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 819742003734659206) (lf 918841538044854318) (lf 135252279214160) (lf 819742003734659206)) (node (lf 16980123837) (lf 9298239971626505338924) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 1130512367248523272) (lf 1892547) (lf 1892547)) (node (lf 114852565098911132447113276) (lf 140753998405750) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11745419399) (lf 1135017068199903304) (lf 11745419399) (lf 11745419399)) (node (lf 12027736550504451858498) (lf 9371810779537410097204) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638257865) (lf 140747891392526) (lf 15638257865) (lf 15638257865)) (node (lf 3244301) (lf 101164465389580) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 738672805482364950) (lf 13221666949)) (node (lf 35737416622125) (lf 9371756724247253647390) (lf 35737416622125) (lf 35737416622125)) (node (lf 130856783528078) (lf 131954281152576) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856913457) (lf 1071947981182058534) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11745353871) (lf 810737553727979550) (lf 1044926379995037734) (lf 11745353871)) (node (lf 9076626847213796245654) (lf 7527082324569524437036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794717) (lf 131956428636256) (lf 794717) (lf 794717)) (node (lf 140204444672183) (lf 138001997496390) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 156136825651220) (lf 12080144436) (lf 1071964470836330564) (lf 156136825651220)) (node (lf 12953575607) (lf 9297978763947629002798) (lf 12953575607) (lf 12953575607)) (node (lf 7852564549) (lf 698139315498287116) (lf 7852564549) (lf 7852564549)) (node (lf 141304358887647) (lf 8781325793804024987656) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15637717129) (lf 1135019267223158860) (lf 15637717129) (lf 15637717129)) (node (lf 40136939708425) (lf 138550545711156) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 1044920335634071572) (lf 15906726091) (lf 15906726091)) (node (lf 3473695) (lf 140746884251660) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3260771) (lf 1153030366324899862) (lf 11208302727)) (node (lf 8929043885775664726162) (lf 7527172388865490616350) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089988771729391762) (lf 112163608428616) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140753663541480) (lf 127553751547952) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013707411) (lf 1144003926154002462) (lf 1044942872669356080) (lf 12013707411)) (node (lf 516147) (lf 8265006130714777223212) (lf 516147) (lf 516147)) (node (lf 1843423) (lf 9372026971011221946454) (lf 1843423) (lf 1843423)) (node (lf 9372058511608756486326) (lf 138004547862608) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1335331) (lf 1080963977066709046) (lf 1062977062656868432) (lf 1335331)) (node (lf 175926223028272) (lf 8855355985369596788782) (lf 175926223028272) (lf 175926223028272)) (node (lf 7986815079) (lf 1130531059214909452) (lf 7986815079) (lf 7986815079)) (node (lf 141304358772929) (lf 101164197216264) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8633859947400709554314) (lf 17046683715) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047028745) (lf 8855301946572114755638) (lf 7047028745) (lf 7047028745)) (node (lf 132507057873069) (lf 1130512368188047382) (lf 132507057873069) (lf 132507057873069)) (node (lf 3375405) (lf 140749837549582) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 882786895388868628) (lf 1597573)) (node (lf 8707709974640019669132) (lf 7084324430306089467934) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 8855401025763917086774) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 90170356006948) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 3228021) (lf 1107975676205858852) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 139648580960286) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120967241) (lf 9298239987019668127816) (lf 8120967241) (lf 8120967241)) (node (lf 139104664576181) (lf 129754721378412) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5838725143) (lf 1080958476085649452) (lf 140753998102576) (lf 5838725143)) (node (lf 4362575925) (lf 138550008840236) (lf 4362575925) (lf 4362575925)) (node (lf 843843) (lf 698139315229851656) (lf 843843) (lf 843843)) (node (lf 1153058410315186360) (lf 1108015261108060268) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 125906229502117) (lf 918844280247222339) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940559313576148996) (lf 9298276001523035996206) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 1130512367651176462) (lf 1908841) (lf 1908841)) (node (lf 3293443) (lf 1153051256106614792) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 1153029266679037972) (lf 4630618117)) (node (lf 91277957943850287122169870) (lf 8264925058224903012382) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464460) (lf 8855337980866691924032) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203773485231) (lf 101166211096614) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112711552835717) (lf 3383707) (lf 8781695104366632828964) (lf 112711552835717)) (node (lf 105015777091735) (lf 6715398563727063498796) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827019) (lf 9298167931624653324364) (lf 1827019) (lf 1827019)) (node (lf 66528440148023) (lf 1130531062973005892) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963870386419851398) (lf 1008901984982138926) (lf 1071986466035187820) (lf 963870386419851398)) (node (lf 1135012671898681516) (lf 9372080991117006307372) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925283) (lf 1130531058946473992) (lf 1925283) (lf 1925283)) (node (lf 9445872513900345131228) (lf 7231763262812585050120) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100617059360903) (lf 13691543628) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 8855337974269622157364) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835899593) (lf 1130493676355878932) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293455) (lf 882806691430170636) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1153012774138593302) (lf 1006706695)) (node (lf 1369155862660497452) (lf 7896026205547059920926) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 62127843418185) (lf 8265105220901695832128) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 1130538757541249062) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11745222795) (lf 900809546275553310) (lf 9076861025044543668262) (lf 11745222795)) (node (lf 12416639157) (lf 9371756731943835041836) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 136355548954736) (lf 15101305037) (lf 15101305037)) (node (lf 140204310421719) (lf 1130533262130511942) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1288081172555022350) (lf 1080962877555081268) (lf 8707908145663846449220) (lf 1288081172555022350)) (node (lf 12819292335) (lf 7896071250339426730030) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 747682759690207244) (lf 16443580645) (lf 16443580645)) (node (lf 9445881521099733975230) (lf 7231871349203642138632) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 127554490237064) (lf 14362632278) (lf 127554490237064) (lf 127554490237064)) (node (lf 7047028807) (lf 9298122882434240004148) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 1130534358286712852) (lf 1941613) (lf 1941613)) (node (lf 3195173) (lf 738668407435853838) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 140747555340310) (lf 13355835527)) (node (lf 64324987297813) (lf 8855337962174994251806) (lf 64324987297813) (lf 64324987297813)) (node (lf 7986667543) (lf 9150503904843137646664) (lf 7986667543) (lf 7986667543)) (node (lf 7852679219) (lf 130852286480432) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 810742501865848876) (lf 1062958370958917680) (lf 7748434236364146507923)) (node (lf 1548467) (lf 7527172396562072010796) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 9150666047623862812768) (lf 14967038111) (lf 14967038111)) (node (lf 8121147497) (lf 138005084799056) (lf 8121147497) (lf 8121147497))) (node (node (lf 417827) (lf 1144014369366499382) (lf 1108015258624950352) (lf 417827)) (node (lf 12953559225) (lf 117659421818926) (lf 12953559225) (lf 12953559225)) (node (lf 7449927751) (lf 1130534357749841932) (lf 7449927751) (lf 7449927751)) (node (lf 141304224686305) (lf 7305793433487435923464) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 33538393350181) (lf 1135024762163740739) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595131529) (lf 8265042165009354391606) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091621) (lf 1062934734277804054) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408175) (lf 1062927584633421838) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 90117) (lf 3244337) (lf 1153052356020912142) (lf 90117)) (node (lf 90673421238059478307651620) (lf 1135030262339436640) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127556839325832) (lf 8265060179407863906358) (lf 127556839325832) (lf 127556839325832)) (node (lf 132507057627309) (lf 140754333909014) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 4899020807) (lf 3195245) (lf 747687701318516772) (lf 4899020807)) (node (lf 101716973740181) (lf 7896125284738862252062) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 131954818023496) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880243) (lf 138005219033136) (lf 16577880243) (lf 16577880243))) (node (node (lf 434197) (lf 900814488306475052) (lf 134148203872304) (lf 434197)) (node (lf 1564843) (lf 9371846803936382615596) (lf 1564843) (lf 1564843)) (node (lf 6510338129) (lf 9372081019704308629600) (lf 6510338129) (lf 6510338129)) (node (lf 141303956300009) (lf 1130533264412213352) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1351717) (lf 963875884313002048) (lf 9076861061328427384936) (lf 1351717)) (node (lf 581699) (lf 139649654702126) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 140747891376140) (lf 16040927463) (lf 16040927463)) (node (lf 9482770506747171700960) (lf 1153029265873731592) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1204363) (lf 3408193) (lf 140747420860436) (lf 1204363)) (node (lf 26941189316623) (lf 8264916051025648255006) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 9150593966940080570422) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503521126143666995246) (lf 1130533259848810532) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3020005387) (lf 3449251) (lf 140749837729828) (lf 3020005387)) (node (lf 1499191) (lf 9371909846634584522782) (lf 1499191) (lf 1499191)) (node (lf 778333) (lf 117661435084876) (lf 778333) (lf 778333)) (node (lf 1135043461982863588) (lf 138005085356148) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 100615985488019) (lf 819750800632234030) (lf 1107993272821661764) (lf 100615985488019)) (node (lf 499765) (lf 9298122878036193493036) (lf 499765) (lf 499765)) (node (lf 1892581) (lf 85221278351368) (lf 1892581) (lf 1892581)) (node (lf 2072827) (lf 1108016360619688046) (lf 2072827) (lf 2072827))) (node (node (lf 30239724199943) (lf 13423370312) (lf 30239724199943) (lf 30239724199943)) (node (lf 125907840311429) (lf 8264961099116549947444) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282196222757368004680) (lf 1062934733740933134) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3383707) (lf 1153003977374351372) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 1062930883168305172) (lf 10000343173)) (node (lf 131404458746023) (lf 6715425577628246376478) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040681615) (lf 8265060184905422045248) (lf 16040681615) (lf 16040681615)) (node (lf 17114718383) (lf 1130512369261789222) (lf 17114718383) (lf 17114718383))) (node (node (lf 1215988393071165446) (lf 3539327) (lf 140748628820006) (lf 1215988393071165446)) (node (lf 135801968418967) (lf 8264925065921484406828) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728667) (lf 9372062994310682837068) (lf 1728667) (lf 1728667)) (node (lf 69826975031351) (lf 1098986071620747332) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 172041) (lf 1135002771931029550) (lf 891820483728162884) (lf 172041)) (node (lf 8523358271) (lf 7379517380278345973806) (lf 8523358271) (lf 8523358271)) (node (lf 7315726437) (lf 1098963530357309448) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 8707529810309797806088) (lf 2089087) (lf 2089087))) (node (node (lf 11208532105) (lf 1008918477656555596) (lf 11208532105) (lf 11208532105)) (node (lf 15503909063) (lf 8265060178308352278580) (lf 15503909063) (lf 15503909063)) (node (lf 16175145161) (lf 101165472841748) (lf 16175145161) (lf 16175145161)) (node (lf 3440925) (lf 8560172032700990390284) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 140749837615126) (lf 2617368583)) (node (lf 92487031301390908245950482) (lf 7379562407478526738462) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1513271052884082760) (lf 8855446067257749012544) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 141303419363565) (lf 16845832240) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1171597) (lf 10603749406) (lf 129754720993328) (lf 1171597)) (node (lf 12953526453) (lf 8264961094718503436332) (lf 12953526453) (lf 12953526453)) (node (lf 6510338135) (lf 139654889193596) (lf 6510338135) (lf 6510338135)) (node (lf 140204310192311) (lf 1107994370387132486) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14966579351) (lf 864791194952532022) (lf 1062958370958999622) (lf 14966579351)) (node (lf 17114325151) (lf 109962840309806) (lf 17114325151) (lf 17114325151)) (node (lf 15906676901) (lf 882790748511567884) (lf 15906676901) (lf 15906676901)) (node (lf 141304359002337) (lf 891787497708060680) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 90068884478223274941366282) (lf 16107044931) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 9371954894725486215220) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930605) (lf 1130494776001740822) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211559) (lf 101164599607310) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548871) (lf 3424565) (lf 1153003977911222292) (lf 548871)) (node (lf 130303739125901) (lf 1135039055815114819) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 117659958689846) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 137999715532836) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1122437) (lf 3244399) (lf 882795691481890852) (lf 1122437)) (node (lf 134702859493557) (lf 9298077834343338311710) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108003719927611542) (lf 9150548940839411433544) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329415221) (lf 138001864130628) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 98966046916740) (lf 918841537910636588) (lf 1099005860212703280) (lf 98966046916740)) (node (lf 1466523) (lf 8855355984270085161004) (lf 1466523) (lf 1466523)) (node (lf 140752589668572) (lf 9372081032898448162936) (lf 140752589668572) (lf 140752589668572)) (node (lf 141303956283577) (lf 1130537662458789992) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12148121765) (lf 1116998268757737507) (lf 9076897092324469669996) (lf 12148121765)) (node (lf 1630403) (lf 8855446057362144362542) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 747682759824424974) (lf 16577847527) (lf 16577847527)) (node (lf 9482770504547611443392) (lf 1153030365385375752) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1089541) (lf 3522881) (lf 1071957876316946452) (lf 1089541)) (node (lf 25841409253391) (lf 9371720695450234617886) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 9298239977124063477814) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735783) (lf 1130537657895387172) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5167751181) (lf 3391869) (lf 1044925280483409956) (lf 5167751181)) (node (lf 11437260579116744491030) (lf 9371954882630858309662) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12765696389844770111562) (lf 138552156323916) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1135041812513980596) (lf 17181376635) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118208171532423) (lf 900827139535339566) (lf 127555697705040) (lf 118208171532423)) (node (lf 1024061) (lf 9298167914032467279916) (lf 1024061) (lf 1024061)) (node (lf 1876131) (lf 882790748243132424) (lf 1876131) (lf 1876131)) (node (lf 2072701) (lf 1130538762775740532) (lf 2072701) (lf 2072701))) (node (node (lf 10847144907794593103878) (lf 1080973874818842696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026930679425286276) (lf 7896071253637961613364) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175145191) (lf 1098963530759962638) (lf 16175145191) (lf 16175145191)) (node (lf 3293449) (lf 738667310071709708) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3490125) (lf 1153051256911921172) (lf 11074117765)) (node (lf 1071952929991475342) (lf 8264952079822667284510) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130856783528134) (lf 9371864829330008408128) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129856946257) (lf 1130531060959739942) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171595) (lf 774706001822973982) (lf 140749837746214) (lf 1171595)) (node (lf 7010591510958326464662) (lf 9371729710346070769708) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 136353804124246) (lf 1810525) (lf 1810525)) (node (lf 136905775538359) (lf 140750642962500) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1269899) (lf 900818892459933748) (lf 1153030369411907652) (lf 1269899)) (node (lf 4228243487) (lf 8264961095818015064110) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 140747891343368) (lf 7852630117) (lf 7852630117)) (node (lf 115457101795695841518534718) (lf 828744803935240200) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15637733513) (lf 1117004865827602467) (lf 15637733513) (lf 15637733513)) (node (lf 44535120453701) (lf 123157382692916) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 891797948303196180) (lf 7449976939) (lf 7449976939)) (node (lf 3359007) (lf 1062926485121794060) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3162467) (lf 1153029266813255702) (lf 4765048839)) (node (lf 12282388627) (lf 8855301933377975222302) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 9150666030031676768320) (lf 16309215443) (lf 16309215443)) (node (lf 1153054011731837160) (lf 138001997414448) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1543675923) (lf 1116979577060089886) (lf 17181376560) (lf 1543675923)) (node (lf 1116998273120780468) (lf 7379562415175108132908) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6376054815) (lf 9371954913417183887446) (lf 6376054815) (lf 6376054815)) (node (lf 9372063017957968232630) (lf 127553751547984) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1843359) (lf 12215148598) (lf 8707908146763358076998) (lf 1843359)) (node (lf 1441187619047702576) (lf 9371846805035894243374) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9003074085041038983332) (lf 85221547048972) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304358969537) (lf 140746615554056) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 11745452171) (lf 16912449603) (lf 11745452171) (lf 11745452171)) (node (lf 7047094345) (lf 105565330604086) (lf 7047094345) (lf 7047094345)) (node (lf 110016382146554406048989228) (lf 138001058545686) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3326247) (lf 101164599869454) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 828753600833699860) (lf 1138821)) (node (lf 1062952877763674276) (lf 1144052854756982908) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772246155) (lf 138550679928886) (lf 15772246155) (lf 15772246155)) (node (lf 9298240007368015970476) (lf 1130511269615927332) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1006739467) (lf 3457393) (lf 1062939679261065252) (lf 1006739467)) (node (lf 103915996881045) (lf 131951999451166) (lf 103915996881045) (lf 103915996881045)) (node (lf 794711) (lf 9298167929425630068808) (lf 794711) (lf 794711)) (node (lf 13724918087124272316468) (lf 16845832272) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 2080563219) (lf 1008900880973791267) (lf 1099009158747635760) (lf 2080563219)) (node (lf 2056347) (lf 123156845821996) (lf 2056347) (lf 2056347)) (node (lf 827459) (lf 1130480481410842632) (lf 827459) (lf 827459)) (node (lf 9445854497302812360888) (lf 1071986464089030764) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15369412773) (lf 1135012667535679552) (lf 15369412773) (lf 15369412773)) (node (lf 11953940561512800755778) (lf 9150666020136072118318) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16577781927) (lf 882790748645785614) (lf 16577781927) (lf 16577781927)) (node (lf 3195139) (lf 1107960283043332104) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 882786896194338836) (lf 4630585349)) (node (lf 61026049777679) (lf 7527055295275178770462) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464516) (lf 7527172407557188288576) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735727) (lf 140754334023716) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11610988677) (lf 3506557) (lf 1107975676206120996) (lf 11610988677)) (node (lf 11437512784544503480342) (lf 9298275992726942973982) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2056413) (lf 9371909871923351961676) (lf 2056413) (lf 2056413)) (node (lf 69827109511271) (lf 107762542051396) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 963857191810515078) (lf 11678277678) (lf 17181376592) (lf 963857191810515078)) (node (lf 12685058221) (lf 9372026947921477763116) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 85221278613512) (lf 1892515) (lf 1892515)) (node (lf 141304224719085) (lf 140754334695542) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15503581351) (lf 1135017065582231619) (lf 15503581351) (lf 15503581351)) (node (lf 12027664485213765386246) (lf 7527172400960118521908) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136905372803301) (lf 140754333843470) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162383) (lf 891789696731316236) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 828752501456273430) (lf 13221798021)) (node (lf 62125695688749) (lf 7084369466302363254814) (lf 62125695688749) (lf 62125695688749)) (node (lf 130856783495310) (lf 136352327729216) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856716849) (lf 1098969578946330662) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302671) (lf 810734798842003486) (lf 1062940778772955174) (lf 1302671)) (node (lf 9076653869361651826838) (lf 98967589650476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369933) (lf 136354475212896) (lf 8389369933) (lf 8389369933)) (node (lf 136905775440087) (lf 1044943975603830854) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 156136825651212) (lf 963869287243235380) (lf 1098986069003206724) (lf 156136825651212)) (node (lf 12953575599) (lf 9371765740242601426990) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 698140415009931276) (lf 7852564517) (lf 7852564517)) (node (lf 140204310388927) (lf 1153003977105915912) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 15637880969) (lf 1144026466477916236) (lf 15637880969) (lf 15637880969)) (node (lf 5436416071) (lf 139650057355316) (lf 5436416071) (lf 5436416071)) (node (lf 15906726059) (lf 1130531059751780372) (lf 15906726059) (lf 15906726059)) (node (lf 3490079) (lf 9076861010750892507148) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 1044917583902015510) (lf 13355786375)) (node (lf 1482805) (lf 109961766567966) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 7896125307828606435400) (lf 1761367) (lf 1761367)) (node (lf 140753663525096) (lf 138004279394352) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14161191059) (lf 1144001175226966046) (lf 1062957271447273520) (lf 14161191059)) (node (lf 417835) (lf 8855301941074556616748) (lf 417835) (lf 417835)) (node (lf 17114603743) (lf 9298276023513268551766) (lf 17114603743) (lf 17114603743)) (node (lf 2039929) (lf 130852286480464) (lf 2039929) (lf 2039929))) (node (node (lf 303139) (lf 1116992774085738550) (lf 1071984262045827152) (lf 303139)) (node (lf 175926223011888) (lf 9150503890549486485550) (lf 175926223011888) (lf 175926223011888)) (node (lf 7047274567) (lf 1062934733606715404) (lf 7047274567) (lf 7047274567)) (node (lf 141304224751857) (lf 1062950676256882696) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1417261) (lf 1080981569252753494) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 7527172402059630149686) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639757) (lf 85222218137622) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391789) (lf 882783597659455502) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 81369229557780) (lf 1138823)) (node (lf 1062952877763625100) (lf 7379472335485979164702) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162573) (lf 9150548930943806783542) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826572574767) (lf 137999715794980) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11476770955) (lf 3277173) (lf 140748494602276) (lf 11476770955)) (node (lf 9002857885867424759956) (lf 8265105202209998159902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794697) (lf 9372026963314640552008) (lf 794697) (lf 794697)) (node (lf 139104933028069) (lf 138004548485228) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838921751) (lf 1116987276527599660) (lf 891820490707484740) (lf 5838921751)) (node (lf 4362575917) (lf 139649520484396) (lf 4362575917) (lf 4362575917)) (node (lf 876611) (lf 738675560167014408) (lf 876611) (lf 876611)) (node (lf 1153058410180968632) (lf 140753327317100) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 125905692565637) (lf 918844288233209928) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940561512599404548) (lf 9372062977818008420398) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642313) (lf 85221681266702) (lf 66528037642313) (lf 66528037642313)) (node (lf 3350935) (lf 1153052355618258952) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 891794095449096212) (lf 2483200005)) (node (lf 91277957943849737030778894) (lf 8855220868584682405918) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854107422429315212) (lf 9150485886046581620800) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943791) (lf 138001058676774) (lf 16040943791) (lf 16040943791))) (node (node (lf 918828891447050372) (lf 3408255) (lf 9076861023945032040484) (lf 918828891447050372)) (node (lf 135802505339063) (lf 7379481350381815316524) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056415) (lf 9371954907919625748556) (lf 2056415) (lf 2056415)) (node (lf 69826975260759) (lf 1062957274601717828) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7896026205551422750854) (lf 1080959579020197934) (lf 1108015263054217324) (lf 7896026205551422750854)) (node (lf 1564735) (lf 7527082325669036064814) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 1062934733338279944) (lf 1990851) (lf 1990851)) (node (lf 9445872513900345131196) (lf 666607514862911496) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 127005875364007) (lf 13690830915) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430052551) (lf 9150485879449511854132) (lf 14430052551) (lf 14430052551)) (node (lf 16712016101) (lf 747682760227078164) (lf 16712016101) (lf 16712016101)) (node (lf 3408153) (lf 101164465651724) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543577607) (lf 3490139) (lf 101165136478230) (lf 1543577607)) (node (lf 1369155863667154990) (lf 8264961087021922041886) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 62128917192781) (lf 8855401031261475225664) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 140748629696550) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671480967) (lf 900806791725080606) (lf 1153051258119880742) (lf 10671480967)) (node (lf 136901614297269) (lf 7084369473998944649260) (lf 136901614297269) (lf 136901614297269)) (node (lf 16980386013) (lf 138554572243056) (lf 16980386013) (lf 16980386013)) (node (lf 140204310421687) (lf 1071965573368102982) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1288081174635470870) (lf 1116991674574110772) (lf 8781695121958818873412) (lf 1288081174635470870)) (node (lf 12819292319) (lf 8265006131814288850990) (lf 12819292319) (lf 12819292319)) (node (lf 15638241477) (lf 85221546786828) (lf 15638241477) (lf 15638241477)) (node (lf 9445881521099197104318) (lf 747672310303211528) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127555698213000) (lf 14362001475) (lf 127555698213000) (lf 127555698213000)) (node (lf 4899528713) (lf 9371909858729212428340) (lf 4899528713) (lf 4899528713)) (node (lf 62129722712141) (lf 1130538756333289492) (lf 62129722712141) (lf 62129722712141)) (node (lf 3227941) (lf 738668409583337486) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3228009) (lf 1153049058022850582) (lf 11208417415)) (node (lf 11363464594523139899412) (lf 9150485867354883948574) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 65426780905495) (lf 9298077857433082495048) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 138004682096688) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 819749701120606252) (lf 1098987168514752560) (lf 1220629)) (node (lf 1548459) (lf 109962706092076) (lf 1548459) (lf 1548459)) (node (lf 2089183) (lf 9298240000213807661152) (lf 2089183) (lf 2089183)) (node (lf 8121131113) (lf 138005219033168) (lf 8121131113) (lf 8121131113))) (node (node (lf 1351843) (lf 900825489529700416) (lf 140753326932048) (lf 1351843)) (node (lf 17248559293) (lf 123156980039726) (lf 17248559293) (lf 17248559293)) (node (lf 7449927719) (lf 1098963530625744908) (lf 7449927719) (lf 7449927719)) (node (lf 141304224686273) (lf 882780299124572168) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 26941055082509) (lf 1144031964036055126) (lf 26941055082509) (lf 26941055082509)) (node (lf 127556839325892) (lf 8855337975369133785142) (lf 127556839325892) (lf 127556839325892)) (node (lf 132507057823949) (lf 1071941933532561430) (lf 132507057823949) (lf 132507057823949)) (node (lf 3457327) (lf 1071934784022380558) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 286725) (lf 3326259) (lf 675621311187435540) (lf 286725)) (node (lf 90673421238059478307651596) (lf 1144037461594194016) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127556839309448) (lf 9150503894947532996662) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104127590605) (lf 747687708499165220) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1188989884648439812) (lf 3244397) (lf 828753601907441700) (lf 1188989884648439812)) (node (lf 99517816152213) (lf 8265060166213724373022) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951430) (lf 136352864600136) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9224480056519836713138) (lf 17181138992) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 98966046916740) (lf 900827139401121836) (lf 17180524592) (lf 98966046916740)) (node (lf 1564827) (lf 112161729380396) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348688) (lf 9298276037806919712880) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956299961) (lf 1071984265065775208) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10773132750418740527108) (lf 963875879145463872) (lf 1153051262549065832) (lf 10773132750418740527108)) (node (lf 614467) (lf 8265105211006091182126) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 140754333827084) (lf 16577798375) (lf 16577798375)) (node (lf 9482770506747171700928) (lf 891787498379329544) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1335435) (lf 3440961) (lf 882806691967041556) (lf 1335435)) (node (lf 61026184060967) (lf 8855211861385427648542) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947084) (lf 9298167919530025418806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735787) (lf 1071946881670430756) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5167489035) (lf 3187075) (lf 882795692287361060) (lf 5167489035)) (node (lf 65424633258023) (lf 8855446048566051340318) (lf 65424633258023) (lf 65424633258023)) (node (lf 1007709) (lf 123158993305676) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618513076) (lf 135252279517302) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 118208171532435) (lf 864786796906020910) (lf 140750643200068) (lf 118208171532435)) (node (lf 8389107765) (lf 9371909854331165917228) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 137997836484616) (lf 1925349) (lf 1925349)) (node (lf 2089211) (lf 1130538762373087342) (lf 2089211) (lf 2089211))) (node (node (lf 56628540203047) (lf 1008916278633300040) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878649893058) (lf 9150404814656219037748) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13282196226605860044872) (lf 1130533258372415502) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3178761) (lf 738667307924226060) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 140747421122580) (lf 11074084997)) (node (lf 131403384938639) (lf 7379508364282998194206) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845511) (lf 8855355995265201438784) (lf 16040845511) (lf 16040845511)) (node (lf 9372026984762366017710) (lf 91269867634726) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1215997189164187654) (lf 100066497421366) (lf 882806693175001126) (lf 1215997189164187654)) (node (lf 105015642742935) (lf 8855220876281263800364) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056395) (lf 9372081008709192351820) (lf 2056395) (lf 2056395)) (node (lf 113038991888536552793096246) (lf 1130537660042870852) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 153933104447496) (lf 1144009973803499566) (lf 8560181070686570725444) (lf 153933104447496)) (node (lf 4228309039) (lf 7527091332868290822190) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 1130537656016338952) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902529086) (lf 8781316786604770230280) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15637733541) (lf 1008918479804039244) (lf 15637733541) (lf 15637733541)) (node (lf 14430036103) (lf 9150503893848021368884) (lf 14430036103) (lf 14430036103)) (node (lf 16712016073) (lf 101165002874900) (lf 16712016073) (lf 16712016073)) (node (lf 3473693) (lf 891789697402585100) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764852231) (lf 3490145) (lf 7305793441184017317910) (lf 4764852231)) (node (lf 12282405043) (lf 105563719991326) (lf 12282405043) (lf 12282405043)) (node (lf 1513271053890756684) (lf 9150593972437638709312) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 141303419363561) (lf 107762541953072) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1171593) (lf 1008895937332641822) (lf 130854232637488) (lf 1171593)) (node (lf 136902151184565) (lf 8855256905078282829868) (lf 136902151184565) (lf 136902151184565)) (node (lf 8523620447) (lf 8855446079352376918102) (lf 8523620447) (lf 8523620447)) (node (lf 135805189939383) (lf 1130538759688732742) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12819095695) (lf 900819991971561526) (lf 1098987168514834502) (lf 12819095695)) (node (lf 9371810785588483047582) (lf 8855337970971087274030) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443547845) (lf 1130511268005314572) (lf 16443547845) (lf 16443547845)) (node (lf 141304359002305) (lf 74772159791112) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11745468587) (lf 16644333688) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 9298239976024551850036) (lf 7047028805) (lf 7047028805)) (node (lf 62129722466349) (lf 85222217875478) (lf 62129722466349) (lf 62129722466349)) (node (lf 3227943) (lf 78070694674446) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548875) (lf 3359031) (lf 738671705970737172) (lf 548875)) (node (lf 130303739076749) (lf 1144046257687216240) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 123157516910646) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007368016167116) (lf 101166076878884) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13490004101) (lf 3285391) (lf 891802890870849572) (lf 13490004101)) (node (lf 101716973625493) (lf 9371864810638310735902) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553853078) (lf 9298122893429356281928) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727597867061) (lf 108864000450630) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 98966046916740) (lf 11544059948) (lf 1071986461069115440) (lf 98966046916740)) (node (lf 2056371) (lf 9150503889449974857772) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 10402881584) (lf 843877) (lf 843877)) (node (lf 136905641238713) (lf 1130538761970434152) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11611185285) (lf 1116998271643877440) (lf 11611185285) (lf 11611185285)) (node (lf 1663171) (lf 9150593962542034059310) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 85221681004558) (lf 16040911047) (lf 16040911047)) (node (lf 9482761497348356702400) (lf 1044909887320621064) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 872488965) (lf 3547567) (lf 1098979474081218580) (lf 872488965)) (node (lf 61026049810471) (lf 6715398556030482104350) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629957) (lf 9372026953419035902006) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194343) (lf 1107975678689460260) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887797121270128132100) (lf 3416479) (lf 1062939679261327396) (lf 9887797121270128132100)) (node (lf 11437512784544503578662) (lf 9150666011339979096094) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827037) (lf 139651667968076) (lf 1827037) (lf 1827037)) (node (lf 1135043461982748852) (lf 17181925560) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 118209782210711) (lf 918829992434565166) (lf 129754720993360) (lf 118209782210711)) (node (lf 12953559221) (lf 9371954890327439704108) (lf 12953559221) (lf 12953559221)) (node (lf 1925351) (lf 1130511267736879112) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675216444) (lf 140753864188020) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10847144912192639614982) (lf 1117002669690388552) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026932878448541828) (lf 8265006135112823734324) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835915977) (lf 1107970730014720014) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326217) (lf 1153011673955860492) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3539277) (lf 1153052356423565332) (lf 13221601413)) (node (lf 1071961176664260750) (lf 8855247890182446678046) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 122059348295822) (lf 117660629778496) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129856946225) (lf 1062940781927301158) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11745222791) (lf 783715955963707422) (lf 882796791798988838) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 6715425585324827770924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 138552827412566) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672231) (lf 140754334285892) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 156134677839884) (lf 918833290969448500) (lf 1044942872669454404) (lf 156134677839884)) (node (lf 8523341871) (lf 8855256906177794457646) (lf 8523341871) (lf 8523341871)) (node (lf 7315693637) (lf 140754333794312) (lf 7315693637) (lf 7315693637)) (node (lf 141304358953199) (lf 7231799291609604079624) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12416491657) (lf 1117004868713644108) (lf 12416491657) (lf 12416491657)) (node (lf 4899528773) (lf 131953475846196) (lf 4899528773) (lf 4899528773)) (node (lf 7449960491) (lf 1130512368053829652) (lf 7449960491) (lf 7449960491)) (node (lf 3408159) (lf 1071933684510752780) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597689991) (lf 3195235) (lf 891795194960723990) (lf 9597689991)) (node (lf 16308953267) (lf 9150449838557864919070) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 9372026958916594040896) (lf 14430134419) (lf 14430134419)) (node (lf 132507124990184) (lf 10402529328) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3422724115) (lf 1134996726899245086) (lf 891820483057057840) (lf 3422724115)) (node (lf 516157) (lf 105564659515436) (lf 516157) (lf 516157)) (node (lf 8523603999) (lf 9150666042126304673878) (lf 8523603999) (lf 8523603999)) (node (lf 9150697582724241866934) (lf 138004279394384) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1843393) (lf 12214362166) (lf 9076861042636729712710) (lf 1843393)) (node (lf 175926223028284) (lf 112161863598126) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892455) (lf 137998105182220) (lf 1892455) (lf 1892455)) (node (lf 141304358904033) (lf 882806691161735176) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 15772016811) (lf 17046683683) (lf 15772016811) (lf 15772016811)) (node (lf 5436416009) (lf 7896071254737473241142) (lf 5436416009) (lf 5436416009)) (node (lf 139104396091627) (lf 882790749182656534) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244331) (lf 1071957875914293262) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1153012774004375572) (lf 1204357)) (node (lf 1062944631225090188) (lf 6420241643651337650206) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 139650191573046) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 891802896575283236) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2885787659) (lf 3482023) (lf 1071946878650023972) (lf 2885787659)) (node (lf 134702322458773) (lf 136350046027806) (lf 134702322458773) (lf 134702322458773)) (node (lf 712777) (lf 9371954905720602493000) (lf 712777) (lf 712777)) (node (lf 139104933028083) (lf 127555698122856) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2080563207) (lf 1008900885470511148) (lf 140753461166128) (lf 2080563207)) (node (lf 9224227824150015983770) (lf 131952938975276) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 827427) (lf 698136016694919176) (lf 827427) (lf 827427)) (node (lf 1153058410315284664) (lf 1130534364192292972) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15369281669) (lf 1144019869408149568) (lf 15369281669) (lf 15369281669)) (node (lf 11953832472922519257092) (lf 9298239972726016966702) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15503777959) (lf 1130511268139532302) (lf 15503777959) (lf 15503777959)) (node (lf 3219847) (lf 140746615816200) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 8560172037099036901396) (lf 1409392645)) (node (lf 91276186993368266130636814) (lf 95668115193886) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 990904631520952460) (lf 109964048269376) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194287) (lf 91269867372582) (lf 16175194287) (lf 16175194287))) (node (node (lf 13758472325) (lf 3539325) (lf 140748494864420) (lf 13758472325)) (node (lf 93696104730988573316399126) (lf 9372062969021915398174) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810587) (lf 8855446073854818779212) (lf 1810587) (lf 1810587)) (node (lf 69827109511255) (lf 138001863278660) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 963870386419851410) (lf 11677491246) (lf 1062977067757174888) (lf 963870386419851410)) (node (lf 16980091061) (lf 9298276000423524368428) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 137997836746760) (lf 1990891) (lf 1990891)) (node (lf 141304224719037) (lf 5460866824533992112136) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282290311) (lf 1144024267454660680) (lf 12282290311) (lf 12282290311)) (node (lf 12027736542807803314182) (lf 109963242962996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789388489) (lf 675621316220600340) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211535) (lf 76971183046668) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7231862348606289805445) (lf 3211609) (lf 738672807629848598) (lf 7231862348606289805445)) (node (lf 62126769446959) (lf 7379517371482252951582) (lf 62126769446959) (lf 62126769446959)) (node (lf 1071978770662473870) (lf 138551351017536) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722695761) (lf 1130537658029604902) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1433743) (lf 819744752982736926) (lf 1071947978161913894) (lf 1433743)) (node (lf 9076653868811560468630) (lf 8264952087519248678956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761933) (lf 138553498501216) (lf 761933) (lf 761933)) (node (lf 136905775440055) (lf 1130531063107223622) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1302559) (lf 1008905279020367907) (lf 1107993268392165444) (lf 1302559)) (node (lf 12953575583) (lf 7527136368864564609070) (lf 12953575583) (lf 12953575583)) (node (lf 6778560549) (lf 738675560435449868) (lf 6778560549) (lf 6778560549)) (node (lf 9445881521099734106334) (lf 738665108900970504) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101166211170440) (lf 1144026463994478659) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729796874311) (lf 8265105214304626065460) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 1062934734143586324) (lf 16040943819) (lf 16040943819)) (node (lf 3522847) (lf 828744804337893390) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134610055) (lf 3342691) (lf 1062931982679932950) (lf 10134610055)) (node (lf 64324987412517) (lf 7896107270340352737310) (lf 64324987412517) (lf 64324987412517)) (node (lf 7986667591) (lf 8265060189303468556360) (lf 7986667591) (lf 7986667591)) (node (lf 1990771) (lf 129752774836272) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 783720904101576748) (lf 1098986069003108400) (lf 12013723795)) (node (lf 11585104751533025017898) (lf 9150449846254446313516) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827031) (lf 9372062999808240975958) (lf 1827031) (lf 1827031)) (node (lf 66528440393833) (lf 138004682096720) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 319523) (lf 1135007172595253302) (lf 1108013059601662032) (lf 319523)) (node (lf 12953575609) (lf 9298077843139431333934) (lf 12953575609) (lf 12953575609)) (node (lf 7047274535) (lf 1130533258238197772) (lf 7047274535) (lf 7047274535)) (node (lf 141304224751841) (lf 1071957875511640072) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 26941055131685) (lf 1117010366271782998) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 109963377180726) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127639725) (lf 1044920335768289302) (lf 139104127639725) (lf 139104127639725)) (node (lf 3457325) (lf 8560172033800502018062) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1044916484390125588) (lf 1204359)) (node (lf 1433647) (lf 7527046288075924013086) (lf 1433647) (lf 1433647)) (node (lf 59929625468997) (lf 9298122883533751631926) (lf 59929625468997) (lf 59929625468997)) (node (lf 69826438324271) (lf 1044925283906158628) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11476787339) (lf 3252619) (lf 101166076264484) (lf 11476787339)) (node (lf 9002839869819446395028) (lf 8855401012569777553438) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 991329) (lf 9298276015816687157320) (lf 991329) (lf 991329)) (node (lf 139104933028021) (lf 130854233006190) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 30238650327059) (lf 1135001675037114412) (lf 107764488208452) (lf 30238650327059)) (node (lf 532541) (lf 8265105209906579554348) (lf 532541) (lf 532541)) (node (lf 942147) (lf 1130493675550572552) (lf 942147) (lf 942147)) (node (lf 2056315) (lf 140754334613612) (lf 2056315) (lf 2056315))) (node (node (lf 125906229436549) (lf 13422362659) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840344261) (lf 9372080992216517935150) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751488355205487820872) (lf 137998239399950) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3482023) (lf 5534689831825006821388) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 8560181044298291658772) (lf 4630683653)) (node (lf 96218744414351) (lf 9150368773764572102686) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097415308) (lf 9371846814931498893376) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114718439) (lf 882796796832153638) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 3441023) (lf 1153051257985663012) (lf 1171471)) (node (lf 101717107859607) (lf 7527055302971760164908) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826971) (lf 9150666036628746534988) (lf 1826971) (lf 1826971)) (node (lf 69826975260727) (lf 1130533261996294212) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1543675913) (lf 1080971124630487086) (lf 140753327554668) (lf 1543675913)) (node (lf 4362592311) (lf 98967723868206) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 1130533257969762312) (lf 1990819) (lf 1990819)) (node (lf 9445872513900345000124) (lf 828743704423596040) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127005338427527) (lf 13691805772) (lf 127005338427527) (lf 127005338427527)) (node (lf 15503794375) (lf 9298059832039456702516) (lf 15503794375) (lf 15503794375)) (node (lf 15638241481) (lf 1130494775867523092) (lf 15638241481) (lf 15638241481)) (node (lf 3424537) (lf 1062950676525318156) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3539291) (lf 140747555078166) (lf 2617319431)) (node (lf 1369155863667154988) (lf 9150404802561591132190) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 62128917192777) (lf 9150548936441364922432) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992432) (lf 140754334040102) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11745222791) (lf 918823944785068062) (lf 1153052357631524902) (lf 11745222791)) (node (lf 12953526455) (lf 7527091331768779194412) (lf 12953526455) (lf 12953526455)) (node (lf 16980353229) (lf 139654083887216) (lf 16980353229) (lf 16980353229)) (node (lf 135805995245751) (lf 1130534361642156102) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1288081174635470862) (lf 1135006073083625524) (lf 9076843027138708570180) (lf 1288081174635470862)) (node (lf 17114325175) (lf 9150449847353957941294) (lf 17114325175) (lf 17114325175)) (node (lf 15638241445) (lf 137998104920076) (lf 15638241445) (lf 15638241445)) (node (lf 9408965512754617893054) (lf 1153012773199069192) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127555698196616) (lf 15033720928) (lf 127555698196616) (lf 127555698196616)) (node (lf 57729259986953) (lf 8855446060660679245876) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478797) (lf 140754333892628) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309861) (lf 828753600431046670) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 9076861016248450646038) (lf 13355901063)) (node (lf 11363716799950764785700) (lf 9298059819944828796958) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 118211661586583) (lf 9371864833728054919240) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662547) (lf 134150821412912) (lf 16443662547) (lf 16443662547))) (node (node (lf 172051) (lf 819749694678155308) (lf 127550328799280) (lf 172051)) (node (lf 1548443) (lf 8855337969871575646252) (lf 1548443) (lf 1548443)) (node (lf 1826975) (lf 9372026976508780085344) (lf 1826975) (lf 1826975)) (node (lf 141303956300021) (lf 17181139024) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1368227) (lf 918839888039215168) (lf 140753461166160) (lf 1368227)) (node (lf 17248559289) (lf 131953073193006) (lf 17248559289) (lf 17248559289)) (node (lf 7986798663) (lf 1130537656284774412) (lf 7986798663) (lf 7986798663)) (node (lf 141304224555201) (lf 8560172030501967134728) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 59926672416805) (lf 1080987066810892384) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514207752328) (lf 9150485880549023481910) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507057823917) (lf 1130534358420930582) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506479) (lf 140747018469390) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 548869) (lf 3375413) (lf 828744804740546580) (lf 548869)) (node (lf 90673421238057828838834188) (lf 1117024659922944112) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 9298077847537477845046) (lf 1663051) (lf 1663051)) (node (lf 139104127590573) (lf 1130494776941264932) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1122439) (lf 3309933) (lf 747687703466000420) (lf 1122439)) (node (lf 103916265447589) (lf 8855355976573503766558) (lf 103916265447589) (lf 103916265447589)) (node (lf 999917328870719638) (lf 138551887888456) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007157) (lf 17181925424) (lf 2007157) (lf 2007157))) (node (node (lf 10000416900) (lf 918828892922937388) (lf 1062977062656868400) (lf 10000416900)) (node (lf 2056383) (lf 7896125292435443646508) (lf 2056383) (lf 2056383)) (node (lf 17248821471) (lf 9372063014101892137072) (lf 17248821471) (lf 17248821471)) (node (lf 136905775456441) (lf 1130534363923857512) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10773348923200854310916) (lf 1008911880586788928) (lf 9003083092232709718120) (lf 10773348923200854310916)) (node (lf 680003) (lf 9150548926545760272430) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 698140415144149006) (lf 15638257863) (lf 15638257863)) (node (lf 9482770506747171569856) (lf 8560181037701221892104) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1335443) (lf 3473729) (lf 101165002522644) (lf 1335443)) (node (lf 34637904994319) (lf 9150359766565317345310) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939107644646129676) (lf 9371954895824997842998) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194347) (lf 1130534359360454692) (lf 16175194347) (lf 16175194347))) (node (node (lf 3020005381) (lf 3219847) (lf 891802891542118436) (lf 3020005381)) (node (lf 65424633258007) (lf 9150593953745941037086) (lf 65424633258007) (lf 65424633258007)) (node (lf 778315) (lf 131955086458956) (lf 778315) (lf 778315)) (node (lf 1135043461982863540) (lf 138005219573878) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 118209782145171) (lf 900815593925050414) (lf 108863999836230) (lf 118209782145171)) (node (lf 499757) (lf 8855446056262632734764) (lf 499757) (lf 499757)) (node (lf 1990885) (lf 101165472743432) (lf 1990885) (lf 1990885)) (node (lf 2056435) (lf 140753461534830) (lf 2056435) (lf 2056435))) (node (node (lf 10846928735012479320070) (lf 1080973872671359048) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 918844288368394372) (lf 7379562419573154644020) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13282196226605860028488) (lf 1071941932995690510) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3211529) (lf 828752500785184780) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 8781695095570539806740) (lf 13221568645)) (node (lf 855780147877691534) (lf 98966650126366) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14966907023) (lf 9150503900445091135552) (lf 14966907023) (lf 14966907023)) (node (lf 1974385) (lf 137999850012710) (lf 1974385) (lf 1974385))) (node (node (lf 10671480971) (lf 136350381572163) (lf 101166210482214) (lf 10671480971)) (node (lf 135802505322647) (lf 9150368781461153497132) (lf 135802505322647) (lf 135802505322647)) (node (lf 1663131) (lf 123159664394326) (lf 1663131) (lf 1663131)) (node (lf 140204444672243) (lf 1107993270875504708) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1302683) (lf 819754099167117364) (lf 8707755023276515573828) (lf 1302683)) (node (lf 4228309023) (lf 100067235512366) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 1107970729612066824) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902398014) (lf 1153002877594271752) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416508041) (lf 1080976071694614604) (lf 12416508041) (lf 12416508041)) (node (lf 8486466154191170060422) (lf 9371864822732938641460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063176) (lf 138001058529300) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490077) (lf 8707754992490189996044) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617434119) (lf 3514795) (lf 882787995705966614) (lf 2617434119)) (node (lf 12148170899) (lf 7896071241543333707806) (lf 12148170899) (lf 12148170899)) (node (lf 1513271053890756680) (lf 9298167925027583557696) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 141303419347177) (lf 138001863180336) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1155209) (lf 1080953531370700830) (lf 134152767569968) (lf 1155209)) (node (lf 16711622837) (lf 9297978762848117375020) (lf 16711622837) (lf 16711622837)) (node (lf 6510338079) (lf 9150593984532266614870) (lf 6510338079) (lf 6510338079)) (node (lf 9372063017957968363734) (lf 140750777180230) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8191210140077751713934) (lf 900819985864613942) (lf 1107994367903793222) (lf 8191210140077751713934)) (node (lf 1581121) (lf 9150485876150976970798) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 891797947766325260) (lf 16443547813) (lf 16443547813)) (node (lf 141304358969585) (lf 1044909887320358920) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 11611234443) (lf 16643981379) (lf 11611234443) (lf 11611234443)) (node (lf 4899512329) (lf 9372080995515052818484) (lf 4899512329) (lf 4899512329)) (node (lf 68726792429613) (lf 137998776008726) (lf 68726792429613) (lf 68726792429613)) (node (lf 3260711) (lf 140747018207246) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 828752501322055700) (lf 77978150488493595035746308)) (node (lf 130304812884109) (lf 1135043456478969976) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925323) (lf 131953610063926) (lf 1925323) (lf 1925323)) (node (lf 9298240007368016167084) (lf 138001058660388) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1646729) (lf 3342703) (lf 90165322580004) (lf 1646729)) (node (lf 134702591025317) (lf 117658348077086) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 8855446071655795523656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329300533) (lf 138001998348358) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12080816260) (lf 11543273516) (lf 1108015258624950320) (lf 12080816260)) (node (lf 1400987) (lf 9371864818334892130348) (lf 1400987) (lf 1400987)) (node (lf 876645) (lf 129752774959212) (lf 876645) (lf 876645)) (node (lf 141303956185273) (lf 140753058881640) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15369347237) (lf 1116998268757762112) (lf 15369347237) (lf 15369347237)) (node (lf 1728707) (lf 9298167915131978907694) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 137998239137806) (lf 16040911015) (lf 16040911015)) (node (lf 3162371) (lf 1062924286098538504) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 140749837598740) (lf 1409359877)) (node (lf 61026049810447) (lf 7084333437505344225310) (lf 61026049810447) (lf 61026049810447)) (node (lf 121509793800333) (lf 9372062982216054931510) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058031) (lf 1130538757407031332) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11610988683) (lf 3441021) (lf 1071946878650286116) (lf 11610988683)) (node (lf 11437512784544503578646) (lf 9298239963929923944478) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810643) (lf 8265105227498765598796) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 891820488761327684) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145159) (lf 918829986596020270) (lf 130854232637520) (lf 118209782145159)) (node (lf 12953559213) (lf 9150666019036560490540) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 891797947497889800) (lf 1990887) (lf 1990887)) (node (lf 14020088513050138345532) (lf 140754334679156) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12282355879) (lf 1117002671837872200) (lf 12282355879) (lf 12282355879)) (node (lf 1630279) (lf 9150449850652492824628) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 1130538755930636302) (lf 16712016103) (lf 16712016103)) (node (lf 3178765) (lf 828753600296828940) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3178833) (lf 6125057705276382412822) (lf 11074183301)) (node (lf 1071961176664227982) (lf 9297969747952281223198) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130855441318030) (lf 123158187999296) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856913489) (lf 1130533259983028262) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1171591) (lf 783713201077731358) (lf 8560172046994641551398) (lf 1171591)) (node (lf 9076653869361651925142) (lf 7379508371979579588652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 139652339056726) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672215) (lf 108862053679174) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 156136825323532) (lf 12080930868) (lf 1062957271447371844) (lf 156136825323532)) (node (lf 8523341855) (lf 9150404811357684154414) (lf 8523341855) (lf 8523341855)) (node (lf 7315693605) (lf 698136016963354636) (lf 7315693605) (lf 7315693605)) (node (lf 141304358953183) (lf 675614716265152520) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 15637880997) (lf 1117004865827602499) (lf 15637880997) (lf 15637880997)) (node (lf 57729259987013) (lf 136351522422836) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 85222083919892) (lf 16040960235) (lf 16040960235)) (node (lf 3440927) (lf 1107962482066587660) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3228003) (lf 8560181045397803286550) (lf 10134560903)) (node (lf 16308920467) (lf 9371810767442782191646) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 9372062987713613070400) (lf 16309182611) (lf 16309182611)) (node (lf 140753663541484) (lf 16844980272) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10134659219) (lf 1134993975838007326) (lf 107757508788272) (lf 10134659219)) (node (lf 499763) (lf 7896071249239915102252) (lf 499763) (lf 499763)) (node (lf 15101321431) (lf 9298239994716249522262) (lf 15101321431) (lf 15101321431)) (node (lf 9372063017957162926262) (lf 129752774836304) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15033958558) (lf 1008906383028650038) (lf 1153051260267364422) (lf 15033958558)) (node (lf 1441187619047702576) (lf 8265060175009817395246) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449944167) (lf 1044920335097200652) (lf 7449944167) (lf 7449944167)) (node (lf 141304358904001) (lf 891813890416492552) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15771984011) (lf 17046986878) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874249) (lf 8265006136212335362102) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873101) (lf 891797948437413910) (lf 132507057873101) (lf 132507057873101)) (node (lf 3260715) (lf 1107986672933322766) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 101165002260500) (lf 1335429)) (node (lf 1062952877763674252) (lf 6641602572536254922782) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928820162629) (lf 8265105215404137693238) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007367613317292) (lf 1130512369127571492) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2885804043) (lf 3178869) (lf 1098968476816900132) (lf 2885804043)) (node (lf 6936804533563976614036) (lf 138549069316126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 991319) (lf 9150666034429723279432) (lf 991319) (lf 991319)) (node (lf 136905641320629) (lf 138004280049768) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3691241495) (lf 1080958479508570156) (lf 140753863868464) (lf 3691241495)) (node (lf 1548349) (lf 136350985551916) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 1130481580922486792) (lf 876647) (lf 876647)) (node (lf 1121531563521933496) (lf 1130537662727225452) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 99517413499013) (lf 918844286085726280) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 9372026949020989390894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 891797947900542990) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227907) (lf 9076861008551869251592) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 8707745989688981749780) (lf 2483134469)) (node (lf 91277957943850287122169894) (lf 7895990176750040891422) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062962225558880396) (lf 8265042170506912530496) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718443) (lf 137999849750566) (lf 17114718443) (lf 17114718443))) (node (node (lf 13758734477) (lf 3359103) (lf 8707908128071660404772) (lf 13758734477)) (node (lf 135802102669491) (lf 9372080983420424912926) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827027) (lf 9150593979034708475980) (lf 1827027) (lf 1827027)) (node (lf 69827109511223) (lf 1044942876092203076) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963870385950048390) (lf 963865988708352046) (lf 1071984267011932264) (lf 963870385950048390)) (node (lf 16980091053) (lf 9372062976718496792620) (lf 16980091053) (lf 16980091053)) (node (lf 1925315) (lf 1044920334828765192) (lf 1925315) (lf 1925315)) (node (lf 139104664527069) (lf 5534653800828964536328) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15503646887) (lf 1144024264971190339) (lf 15503646887) (lf 15503646887)) (node (lf 98531217821732469624815622) (lf 8265042163909842763828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145189) (lf 738675560972320788) (lf 16175145189) (lf 16175145189)) (node (lf 3244303) (lf 140746883989516) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1153011674626949142) (lf 1105927)) (node (lf 62126769446957) (lf 100066161770526) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 139650862661696) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695729) (lf 1107976778201088038) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671480971) (lf 864780749256523806) (lf 140748629082150) (lf 10671480971)) (node (lf 106115288719541) (lf 9297969755648862617644) (lf 106115288719541) (lf 106115288719541)) (node (lf 1024093) (lf 139653010145376) (lf 1024093) (lf 1024093)) (node (lf 136905775308983) (lf 1062958374113345606) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1288063580368977934) (lf 1008905283517022260) (lf 140750642348100) (lf 1288063580368977934)) (node (lf 17114341567) (lf 105564793733166) (lf 17114341567) (lf 17114341567)) (node (lf 15906709733) (lf 1130493675819008012) (lf 15906709733) (lf 15906709733)) (node (lf 9445881521099734106302) (lf 738665111048454152) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 127555698213028) (lf 14362001443) (lf 127555698213028) (lf 127555698213028)) (node (lf 44535120453641) (lf 9150548929844295155764) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234301610) (lf 1071941933398343700) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178789) (lf 1153003977508569102) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 1098960780235767830) (lf 11208351879)) (node (lf 64324987412501) (lf 8265042151815214858270) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839052823) (lf 8855355999663247949896) (lf 5839052823) (lf 5839052823)) (node (lf 7986913395) (lf 138004547862576) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161207443) (lf 878297596391964716) (lf 108857020432432) (lf 14161207443)) (node (lf 1564861) (lf 9371810775139363586092) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 9372081014206750490710) (lf 17114587351) (lf 17114587351)) (node (lf 8121147509) (lf 134150821412944) (lf 8121147509) (lf 8121147509))) (node (node (lf 352291) (lf 1144014371850010678) (lf 1071986461069115472) (lf 352291)) (node (lf 17248559295) (lf 9371864819434403758126) (lf 17248559295) (lf 17248559295)) (node (lf 7986864231) (lf 1071941932861472780) (lf 7986864231) (lf 7986864231)) (node (lf 141304224751809) (lf 140749837500424) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 24741897609229) (lf 1135024764781297750) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 7896107283534492270646) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307900154029) (lf 1130531059885998102) (lf 130307900154029) (lf 130307900154029)) (node (lf 3359023) (lf 1044913185855504398) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1062930883168043028) (lf 1335431)) (node (lf 26941189349415) (lf 94568603549726) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 9371909859828724056118) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438291503) (lf 1130531060825522212) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7453250302387237781643) (lf 3277175) (lf 1062950678135930916) (lf 7453250302387237781643)) (node (lf 9002857884217955877012) (lf 9150548917749667250206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 991305) (lf 9372062992111659581512) (lf 991305) (lf 991305)) (node (lf 136905641205941) (lf 138004682702958) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 47830836371463) (lf 1144008874291871788) (lf 1044942878038360132) (lf 47830836371463)) (node (lf 8389140541) (lf 8855401020266358947884) (lf 8389140541) (lf 8389140541)) (node (lf 548899) (lf 747682759421771784) (lf 548899) (lf 548899)) (node (lf 1024123) (lf 1099009161364930670) (lf 1024123) (lf 1024123))) (node (node (lf 8412526040113556504708) (lf 13423108168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 7084369478396991160372) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282196226605860044900) (lf 1044920335231418382) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3514795) (lf 7231790286609372577804) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 1153030366190682132) (lf 4630814725)) (node (lf 131403384971431) (lf 9297942726354516951070) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040681671) (lf 112163071557696) (lf 16040681671) (lf 16040681671)) (node (lf 140203773452463) (lf 1130511269750145062) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 25840603750411) (lf 3473791) (lf 101166210220070) (lf 25840603750411)) (node (lf 135802102669479) (lf 95669054717996) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728715) (lf 9372026965513663807564) (lf 1728715) (lf 1728715)) (node (lf 69826975162455) (lf 1071964473856475204) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 188437) (lf 1116988376039227438) (lf 140753461772398) (lf 188437)) (node (lf 4362592303) (lf 7896017207143898185774) (lf 4362592303) (lf 4362592303)) (node (lf 8929278100447367282850) (lf 1071941932593037320) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513899808129212) (lf 7231790284410349322248) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8486322024707295297670) (lf 963882481382768716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512007) (lf 9371846808334429126708) (lf 13490512007) (lf 13490512007)) (node (lf 136905372803273) (lf 85222083657748) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375389) (lf 140749837533196) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 882806692101259286) (lf 4764803079)) (node (lf 1466419) (lf 9297978755151535980574) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078755400) (lf 9298122889031309770816) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13577312605488510795824) (lf 12349300784) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11745353871) (lf 918821190502998046) (lf 107764488110128) (lf 11745353871)) (node (lf 136902151184567) (lf 100067101294636) (lf 136902151184567) (lf 136902151184567)) (node (lf 138553499295948) (lf 138555109113976) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204310323415) (lf 1098987171132375110) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10671546511) (lf 1144013272338382900) (lf 9076861041537218084932) (lf 10671546511)) (node (lf 12819226783) (lf 9371810776238875213870) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 101165472776204) (lf 16443613413) (lf 16443613413)) (node (lf 141304359002361) (lf 101164196954120) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1400875) (lf 15033172035) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 9150593965840568942644) (lf 5436416069) (lf 5436416069)) (node (lf 68726792478765) (lf 738675561106538518) (lf 68726792478765) (lf 68726792478765)) (node (lf 3326245) (lf 747675608838094862) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 1153051257046138902) (lf 13356032135)) (node (lf 11363716799950764785684) (lf 9371846796239801221150) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804116164759) (lf 117661166649416) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662515) (lf 138005084799024) (lf 16443662515) (lf 16443662515))) (node (node (lf 3556941843) (lf 864785697394393132) (lf 129749620490288) (lf 3556941843)) (node (lf 2056381) (lf 9150485875051465343020) (lf 2056381) (lf 2056381)) (node (lf 17114587295) (lf 9298276029010826690656) (lf 17114587295) (lf 17114587295)) (node (lf 136905775554793) (lf 17181925456) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1400995) (lf 12886237248) (lf 140753863868496) (lf 1400995)) (node (lf 1153027620231151800) (lf 136351119769646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798631) (lf 1107970729880502284) (lf 7986798631) (lf 7986798631)) (node (lf 141303956250849) (lf 8781532959386884407304) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 59926672416781) (lf 1117015860944044067) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044945627757707400) (lf 9298059833138968330294) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104396091597) (lf 1098963531296833558) (lf 139104396091597) (lf 139104396091597)) (node (lf 3178801) (lf 9076861011850404134926) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p38213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1249275315870615f423a83b6a6274b7c0d553118cee1b12987c13f20214b7e96f87eaa61b4b24858530b82864042984c11b076d4c1e8f7883ca60b41549279010a607004400e93018522042a97fc011003a041a97ec85f0fd14bee0ba81ad259606ac15190b3043a4be62c5874d252e4bde29a8644a5db4bb404252f58a86168a979d2ef0b454bc61da92efa4b621da002c07b210e01f4853858100ea3f6c0018001000a001c11192d5035605543f5881f108a0edc2398475026a0b0485952ed805e4044077802b020d4bae11281aaa5d3183c973c5350d454b961c0855107314b8e3d69267903e21141da43b387060eca246c38b07ea499a245c48b096e1232970c67b0aca14fa8d2c38923494b2e15492caa5bf207c43f859ea5bb1bec84e829121614b6e018802d1f5511ee2be847b076d4a46024802301364a4418a42d390be1eaa168c2d106020b4a96cc6a304d2184a965c17525954b5e0698134a5ab05d411181ab01824b4e3f292d1913a1eda967c015002204c2966c01102654b2e2ba806703594b2633d87010dd90a8636786d102690a7615082f905394b1e39084e5069e1d1c962d19b02b54b0e27a83bb090947fe27d86310ea91ab61b091fe827312cc256835d0eb104d609c801d02691a9e36891e88c2f102422646138d5a149c35345258c2e149430952c191621fd644a87f4a57f15cc2d152bd83c208e295dc569033d4ae615d82b706294ade1ac82caa56b14f401452b381de04ca958c5230a4a1912324d12b225e192489651a384721c848d152af903e21fa956c56123b54aae452883b0769061e0b980370402061a954c0ef02154a9e2e78614a54b0b8c14c46ef8e4a1c8c3c346eb8dd614bc37752a3a1fe440432490fca4c30bd493088a8a54305f40dfc593037d4a7e1a99200a53b0e2426c83ac903b230c17a882d10394a6e1579299917a20464518810a52f162c3a686e8a52b0e242b483aca5271ba437382c9090d4a461418104a51f05fc0f38028a51b1d34322526f80be49ba945c01f0a7d4a262c083b587060ed2943c38300d60eda44dc88d11354a161328314a5070144083528182fa163c29f527f90d61e9293ec0850fb31f6493dc8a70f4d49e643d8803913a200a93bc5a124eb06ac939c86b10ed49c645287fe909f496c427526f87060ed4936c085107622943d2526b87de0f54698526983ca091a933c0470755499629f87270d021322931c2f51042498645c8814a4bf0cfc1b5525d863a0db21cbc381072d3e7e01b803f1f3d496e452883aa4b312d42638434a4af05cc0c352538e4e494a92ac3810a8e0f841cb47518ea2132433e86a2a4a719f426452518a8e0f942d1524f81de041a926c4ff06c61d6a925c72509ee1b8c3ac5249868e045c0ad52478b7e19ca914c33f2451491619485e90e5d490e282836f2483219443388289123134c2f08890a47f0d5c3ad473f89ba1cfa91ec40f0e5213ec31b875b0606175a087c7230e7a1cfc33d855f0a7d04260848015021d1e5602883a68f27003c3ca8792a4771c943638759096e1a1291cc5050e9248de45b88608f7b228c3de523586c21d72919c55b074948c6328856f0b4948be2a48186a3d30d743ab400b801600048f4522d84da0c52915c265059948a618f836ea44f44ac37c9130a44b229443b522381de04da3aec7250eb948861c4817b00a600a290fc561085a0eb2444c8a51111369e6d48da7099148762b48053075120de42f8836a437229c3ec521984e60baa3efc0f106291e6e3cd87de813f052c04f51e98a8e168c8ef83988f9747a43e5521789b248562048434a427135c2688b2aa407480c3e552118c3209323d1c7cb0f462184282520fa0ba0df482d520d8e4a06fc2c785930eb9482e0be81bea41303d4098520781de04c2902c0df0499480e45c8860a403079412651eba3d614128ffc72509f6190c3ad51fd82fa16540df51fb8ed21dac3af8c66a3f320cc3d8c89d0f61221644e8884a3ef19ec35151f58eca182c57851f389b60cd48f8c7230e7d47be4538830a3db1f0443147f3915a1fca8f5c8ab10c547a645c88a8a3cf20dc42f87dca3cb0cbc8e251e38b8a101242ac831114e21528f0c80b11461f0a3abc7250ead477e41888a710f1477634683250e59476e2e7860ea3b3202c45188aea3af079412451d58b0a171a8e9c1e50c12063c10951d18a461ba28e7c3731165473605085d92389472e2c586e891270d3c52a479d8f3a224a8d8c3272361472645b88a8a3870c8c8e151c782fe060418a51c583ca085a8d3c71f234d470e38f84d70d1a1cb28e0d1ab06d946fe41187c1915a1f028ded1ab06d546ee0c591b9866608428dbc31f06362c02404c8ad101146d61c6838f099146ce2f18204a363135c2f1872ea35f07941998314a35b135c0a851ab9156208a5a1c33f067a2d0a8d4c261055d469e26b872ca34b15941d5486b914a1f82415c79f05d91e863d0882a8f231e444358520a3471d2445f87fb912a1fea3fbc8b90fed468607780289123197c3978891115722b4455519f9042467645c87caa33723043e9c8670fa522de45c88b6a333028410b519785f20b328cac33304253f361b7879f916e22e441043738f3e1f1a1b8cfcb1f6a19347e642ed86e60bb41b8519389a20c740a8519189ce0d040ad518f867a0dc28c6c40f0895) (ReplayFast.packedGroup 6 0x42210ac21505f6086a85ac4b108a142b62b2848ca0ab18d43364f578f66001432b90ad0ac212323dbc7b3038e4154843908f27321edc7ed483ba5ca20ea3dbc0050f66019c2ba81750f6d1d4601e83988c43001485383d91eae1d4437990a70f66001484e86f90df642cc85890b5038e0b0433d8621210d48962e7860c9eaf4154987908f214e00141ec90550ea21bcc8538005266a421c23d90b31eae15042a290b10cf64b743544f57a14e00143a886f30ae60e0c7ab881f0fd64c8408d83b71086217c43e92fb2169386e02383fa9c330584098488f8ae6223c91292be90774c048584751800a429c1ec939d0ae6386c70c908f246242bc96d90112722429484e883b114a21dc2d185a525ea4e0485a85410c8e42b4858873306fa173c385860d0f0a10b4214875090774e74002908f1076415485383d902ea15cc1c1931ea5b71ecc9ce8005211e20ec82a806f214e15cc1ec9231215e010c077888f114a21dc2d185a525ea49449c090b50a82191c85690a521621ccc2e783890c1e042c96d93a09077001485383d9273a04fc41d847b202242742a28547216642c49ba90a4a613158499f483b82ea15cc1c192bf10ee22943f0883b261206b23e3c7c705ea219c40d5335a66a42729d0c333251e08429cfc27302154e763d99087272b071c84e5335838e1eca97dc0050ae649dc2d090af0c8e4e5497d530b903e1faa93ac74d0dd5223e0ba83830fc220ec0d69335076d18860029297215e423c0ba85730706194411292770356143c3f5881f108a223c1db930b0c4148c60ba9231044a49d2985c47326154e6e2048438a73303943d9532b8b164caa93bc175044a194493b5397a4e616829cac00524cf15cc933531f8fc220ec0d681ab076e0a8c1118473263d4e4e27b9234a72300f492891df07314e3e93985a2a71b4bbc2d0538b8812112a98fd31f02694dd6380937487330e042a38398a71346fc1b4537d87064df29c3d253099203dc238538582ea08cc0d5538387020e629a5c17503594b6e02692daa67b15cc971532b8e9a1b9a985c7430dd506fe03d817d059206fa96dc389000a15cc95f92f50a824d2c85652918abe4caa7abc845000a21fe2b983b48f6742747ab930b08e64cf4853838b000a0fc42cc8e1b1c3207640be807f0282415424182bd216647f42b886f9043a050c80880ef240e05540b0815f1fb601643d9808500564b6c014929105124aa23d9c0050f5a1e9440f88a510fe1ecc92880c1214a02440288028a67b00141f883830ae6017c1db88431076217c452887d0f4a4e0499e90b0a703151437d92bea6ff0364014530b800a3d5c2cc909d03b24c2c0a0905500f60af4911537d88ee0eda9bdc5950b1a421c85792eb82ea4baa9bcc57526394dde2a3856f0ca21682978c57325e14dd633d856526754dce028924ea6df00bc042536d8b9e1ccc30652af8f5a4abc2d050aba55e1eb21d5c6432469001684e800526de3d5a002c00521560eac2ad83e721490eae9b6838b000a0f241f390a507564c2a223c44709914dc61c5807d09060f1a1d5c051075548e62729238a6df074c8554883914e220a229c4090991113e22784b908a54db68538005215642741ed81d31ead4dae0629365914a1eca445c89d11154d4e0ff854d083e4d1a98cd27104b13eae0ba9352902b188c3f5881f111d1ede11181ab0fca22743db80c501263eaa28ac8b9102a0bd2002c515000a01cc7ab807d26314d7e2dd853ea663161c9984005a15642740e980049f57039c7d540058a2a429c9af90870b023d5c84e9365000a423a9b4c6770dee1b129b3c333053d001603a8fdb00ae4c743f088a50f4a0014042531d82ea4c729b2d3191ead4d8e278850aa6c319ec373535f9eae01ec82a8011003a04f40839010a6bb155c2e786610c21144628886c4a6b70cbc10845158a2a3d5c85581d321394d661c483aaa6af12fc25c8484a6ab03947ed53538356096c938d2710fc14d4617d8246a69f149c373534d889a12fc242534b88620eb299fc389009a4cfa141c28905060c529a4c40908a14d1e2e585eaa68b0a44084534388e61baa298c5310a6600a223dc383055211ec99092fda5fa210a9a0c38b0aae01341f9933f88620ea299bc42f08561322998c55b266d4cbe2bc83b4a5db229c41892e48a2b42ac28a92eca4cf499c3f553058d8e14fa3d5c05f2629145628a850d0f564c1298dc50d24dd4c16853805f26364c14042531b8a1a4b8a3d5c7ab00ba4c6c84347aba65e1eac42f87e926364cc4843533d810a05040a1802b213a41548088291255121b6453886d0a414cee14886a8a673008c05d533787e6171a982c14126094cd623982a3026d4cce2c0926ea5cf4b9c306532b8cf61ccc35152eda1564bb498d908700ba4cbc3d5885f0fd21e9c4538831266601740ba858707160f1c8479335216615fc0d5932b044a42ba99ac48326314cce1f9932d21494cc60d5932b215e0894847532d87024cb2997c38b010a00ac01990a507e6156c1d5532d80660e62995c4491fb6088c84753298f821f32993c1ed062949ee93d8830a64b00cc972532382ea15fc15481aca5db4bb4855532182ea16040d6531f82be3f6a98ec22303554bb698c90a72636421c02f931d25d94c160a1802b26094c763d6881f108a4a2298dc1c921394c660a09054a62f)) (q (ReplayFast.packedGroup 6 0x1e3c3d780aca7b7214c23153d9872e477c2d0531f80c64c7a9ebc03703f6495a93cc25924f216929eac0b7086d169e2d390bb039a44ea8fcd21b10f216822d3c0e51ffe47e40479179008e443c89d91a52316074c0e3918321b20fac37d85a6a3f3457c01f8555221e03940738fff22f23f4c1ef81fb0832024c8fc53d390721e6c0c453d1a1b24f3e0e4913aa79b196c8bc530d8b064c329e5c55524ae479c9c153c98606085a9e3c4f526914e7e27a8484a4e700fc9cf8188887b15d49394437886e12c421e53c58b0201ac11290b2a78700f41ca53118ae60f541da883f24b6214c43b9310a78309142c7920aa5274a4c90e53bf88de1a0c07c537d80d24df29dec6950a7d4eee0aa816ea773105430653a786a20dfa287c50f274d4ede2b093b588620eb29d9c65b0c9e42529d8c265052d4ebe0f6853ea75b12dc25f8450a757477c2d25361a4b64d829d4c4bd098e11329d3c2290c454e9627e81668b3b477c2ce53a1893a4e829d1c415075947e605691f9072d4e862498ceca73b14040b75399882e49529cad2e908c54e4638490a4a71f1024219538d86ba0c529c3c4db08e14e0645c9362a6f71f048c953798a8619542ce53718ac20eb293ac70524e94d8643b9244a4e7493432d92728b4f493432d886b0b4d4d561da864f27194d4e92d8f9ea43b00e490e533f82360e0a988c4630b421054988533589fa0d6c0b3400f801e0312997c0470ab60ea2990c635089d4c7e04993138446469a988c54107514c3e1da92ef0b494c3633285c6a60f161437f9360a5f705f401452f584d603e2968c50d072d003e968800ea5e74c1c1c152e990a620ca2d3c8770b4b169c28685a4a5c315849cd52df80e6429a96ac4ff02cd4b4e206809ea577385470b84c8a143414c15490a0a52b10641cb5293a3be4912939d27324894a469228547007a4a2643c9277a3de4e0a926c06326f1492e2ba81aaa48b151c2d0523f8b1a0f1a919c6f50b3d48c62b9865b076a213c23350b98cb6194c85c522f9f3e487e97e9086a32f465c1bf521d88324952906c71b0cf61c628ffc065236542ce8598f9ea16f196c32c90b6a3fb12dc25f844ca3eb0d6416651dd8ab64d628d9cf9f0b02088c85951b19156217a8d3c0c525a606aa859c845261606aa45cc4ad117142c62788616a15f16541e350a78b0e0f1a45cc4b1089922b68da9386914b164c94948918e3e2242451c76323e9227e2ba9276913b014c94a489582fa4832446c329236521d61ec938090e701649bc48718c9a4d4a437c05d2639219e1c492e088f701ac23d486582e648ba398c71f24890ede38f8730830b05cc0c2418982e606221c9c38107250e561c0839487370e041cd41a782ea069a1c1c383076d06ae0ba81aa835305d40d447458e421d123a5c7210e951d1e390874690bf1c7c8d8485d8e3e4772396c71f0e590ee61c183b88e5f1c7c39747498e421d223a8c3e50ea120b637e92908fab20b43ea47c9905a1f2240bc867102d212e4338864903f219c4254263903e098a3d6c81f0f591e6642f87989087217c42147b990be1ee2424c8951091202e451880a900b22b440247ed915a1fb2423c8ad108d206645c8818901b22e4406485b911a227a3cbc89d0f2d214e44e88528f1f22943c7452190ea148242cc8730a41215e4388520903721bc29044ab90ba12aa40cc8570955205e42d84aa900b216425542f590360bd23f7c81905e91fb640b82f484c7201413141e38fde078a3cbc7ed03c5003e3cb800e8f1f1e3c00747998f32003a852c7330abe4ba284ec5350c1d423e032932ea10f01ac99047ab87b61eaa808c17b2575061e2a781869fb71c948ff4f9f80d64a227abc03b1f3d1cfe391873e8f2b0e243ca48a78e4a48fa41dc389243d1d6e1c4923281f3052407c46858e4e1a120f8c17f03e11d5639287548eb31c943ac473d8e4a1d6a0cfc17b033d0e9e1c483a6875b0e241d645d78e52175a39dc7230e791ce6391873a88e31c8c39c43c787160f1a138c18104e10e3e1c7847082cf051c0b347418e461d02418c32b234d0ea61c483a8874b0e241d243ab89f60eaa3f5c59126e11f861ae924a8f6f1c94926462180fe47f21d8c389243906b618483030599000e3d98003214e18840329354800b15cc1c192f30761000e97a87b3272a00143d9800307ea42941e490870aea1edc9c89251202221dc07788a50fc200142ba81750f661edc03783bb246204cc0d6815f00c63f6a001d087213a4e6400285750f661edc0378fdb00c642bc239848321663d5c3f590a505460f94928939110f2404445392071062055441d908f00064b52857cfdb00c600142ba838b0f661edc03783c725be1634847850f215e088c328881526f5031e06380289eaf018c97d80050aea05d484782231eae4c4a3f5d2fb000a15d40ba87b325b61fac0d648a187ca4e423f5c3e50fd6429440f90ad11424c4485852df8f661edc037838b078e163485780050aea3f6c031908f0ca24b7c9bd53018a1e188a97dc7b3000a15142a390b1215a429297ac7b7000a1be437d909d216642c4241859125bb0b04964483b8f6e03bc3d9804310754b6e2ba8175271e06b2918c2a30f660fd485283c9000a0eec1de92310df21bec84e930d216548c6002857505461ecc3db806f026e03bc9c890108f6f1edc84e421b84e6) (q (ReplayFast.packedGroup 6 0x51d63cc8858a8e71b6c37094718bfa17c429f544b89d2512aa37c3430e8d51b62e7855f0c19476626b91d8a89f136c19b84f30ec60d748f887590e7a17d4a275439866e50e2a32c0b328c951ae0f280d50c860d84126546983160a5aa33c61b0e9151960578028a8c7062c0ea5461897210e2a2fc43528bb15849ac4817902e22ca8ded1bd0e59516e0da82caa30713b48c1545986d6515e8d5872ea8ab0cdc3ba84db0e75207e40f8420a5334a643a35453855e514640887cea873136ca1c544f8b16043aa26c8b70e9150e63bc9438a8971ad43a354498656135c2ec872ea88f062ca2194458e66084aa21c18b053151061e1853ea87f1a1c14d543d81f60a72a1dc077005142ee29390baa87318048f854378c0602dc10b543581aa4a7aa19c2910c2550c611182aaa85f178c42f92c1040550b61a6834f1461509e1a787472823466c0ae540ba4a61aa2676c6b70d8633b2a04c10302a1476613083250d1a217408191d904fd500e14f93d18612084a253c303042510962538424a5bf0d4c12651a18d861d1a8c1c34922f31adc3a3516d82a21eee3dd8144903f207c45947bb8f821eea8afc21103d2183285dc5350c19412608886af059d3f4e0d782469f2f15549eb45a787ee4b7a287c0752341086e8c190490b4e3e5c10d802b006200cc85d915f0aba4d6210dd3d10a1e086c224916d0b4e3e5c8bc83d71fa602129e8c50f043611248b685a71f2e45e41eb93d12091460e82483c923060fcc8b6940327a31e9492d8f9f27a1500e1e48fd30b4e3e5ca058084a7d301d4971c0ef2441460e2d38f9722be00cc82483c90436143c224916d24de16049e8513ba4fa4f5a83ec50d03553f4e287821b0b4e3f4c7cb50498436143c2d38f9720923f4e02f8fd2a093086c2878fd30b4e3e5c8c1802f209241f485d913b051a04228c1c5a71f2e460c1ee857325c650429f3c6f30b494f9603b93c0a21f152401887a70f4a486c43588650312492c19081e10fdd41f62d38f97230641f48b683dd0ae6502286cc03124fa506283ec21b0892143a3f7c57500ba492c9a58261068a08e43fd87ee9fff15d42a4865b0b413f4e224916c8fe3057c09d421b8fe2169c7cb8fff00b241f48af8033010a1e944358fd321b2086c98e910e843744ec3f885a71f2e3ffc02c907d22be00cc04287a724364fa47e990d90a1a15d48c181cf043642ea3f8d07d27ca457a118c549006215d402c87a70f4a486c4358865031221cc925934b04c20c8411582310a2a1fc4102507da2f24f9ca0193e900a2169c7cb8fff00b202140a0803120fa44ec9f090baa8073f4c86c85a71f2e3ffc3d2886b2806460c439910ea8071e9492d93e900a23f4c86c855b22f24f9c7cf940322d9507690d821aa82f00bc1f39382a79f1fa41e4941c9fa73f4c9e791828437086c0c452738aaa49caa07c04b01d14f36024810c9fa7505c2d38f971ffe01647e9915f006602149d1c54724ef49dc3d34fd38b4e3e5c7ff910f00b23f4a8c5c04d074d3f4ea0b85a71f2e503c04282d310fa4f342d287a910a61e9c90d86fb2276462c0e090bb28323f4c8bc804d0aca4e8aa07c5a7281e3e5aa10c5650759503e018940ea83315249eb540fa81e42eaa09c80304b14f7e2b983dd006246262a492ae8a1f46249ef91832832509c85d850f0a9215bca09450fa84241f42d38f9710fa0b4c287542b8a9215bc32891f927ad50a601680590109509ea1387a510d646242d38f97281e436402e92eb221d509ea10907d0b4e3e5c287c50f00ae017402c90d91ffe057c2d38f970286412489d82bd240d143ea0c85a71f2e143c7e99425805a0212a10d4190b4e3e5c2878fd3005a016c042913b284242ec2d38f972312016c3d2886b0382443c97590d8a84715a40299358a843169c7cb805b2832143c7e9918927be460c2a4941b22f1507e43e941d85a60212a0dc02d0ade193c957d2af010950669ef9183282f169ca0b8f968a1f4f7c8c185a71f2e143ca0bc3ef22f1505620a8396a82716843279178a823169c0428f968a1f502c2d38f9701c63ffc02c808501c63ffc8c493df230615bc3d282d3111221f488786510a1e1682a07c1c122755036119924aa81700ac2d38f97006242ec0179049028241f489d93e181de4f8a9d1d3a308c54d562b79354a7bf169c7cb93e122da4f7c8c493e122da443ca0593c521b1502e8c493e122da15e42d38f97038a42eca04c03124dd501e02891a4a7c3169c7cb93e100ba4f429f0d3e127d150160fd8258a7c345e42d38f9727ce4f840158031006642ec8af855d28070fcc9ac53e78b4e0fb47cb53e1a21e46248bc86530b4e3e5c04287a70f5247bc42993e127ce3f4a9f0d3e1009e014485d93fb22bd4f8623184150832457c2ad93e0888f110422352eb8af64baa9f3c0e3221e46242d38f971ffe44ec9f3886b2806072486c53e7a27650142d38f9700b21e9404285a727ce3e5a9f2c5a727ca3e5aa02c5a71f2e00c40e790baa80715ec43754018ab21c242e353ff882a4ff62aa8396a7f7155494a53f98af200b493753f78816175a9fac265059d4fce9a987a4a7d34fa482453f18af60174119808527df49fc0d553ed8af249ba9f5c84307694fa62d381431f2d4f9e1f69178a7cb0f8c8bc53e3851a04129f0c3f307514f7e1eb9178a7bb196c1ea85a08f5f) (ReplayFast.packedGroup 6 0x14469f81431bad21c66bb802b1d7e107c1cd4815920a0bf41878217098e052425a814b2442013c21d88151d7e35dc6eb841f03fe06440818ad0902b2414326804502960524910802b102a07fc4388d2b110e38f4485c2250af6017412c92710355221e0a58149244207047444871883e15344388887106e0e6a40ac64d0b960114688881529e6356240ac2250af6017440a81aa920b0bf41878217098e052418284b502962724482817b030648849f5802908760e2c48592fb03fe53e46bb8d631ace3564a7b82490c9a08946b7893d03a2170c68883d112554bee1c584b5098e10ec18783051ae63c4c75d8ed725f609247268225015624c297dc5790072070c0e28d3b1e020f4402f80850ca242ac922490b85fa0c3c10b89050296052425a84c7244210ec48594fd05fa0c3c10b84b5098e052c0a48905244210ec485817b00524fac0c189c9060a53e412492fb2a0124164e482fd061e085c0a48305029653eca8694f512162414124817d00520e24a82838929fb35cca818eba920b53d44858149029623dca8092fb1e26388411280371c9a05f4014890529fa3c0297dc8f71216131c0a484bd0296106c779844b044a0e2c97d8e44aa0323dc0a4814b1ae635dc1128d5902fa00a41c49504a9eb5404a7a8d72aa0307ec0ff8e209b4f369c11482231ca1369e26384bd096a130c6c582251b4d53ee17e830f042e131c25a8e7529f6356a4e4c2fd061e085c26384b5139239d46ad93eb29f710e470482011216106c73653eb9ab639d42638149096a052c0bd9221005210ec732838b083e153401c8e6927d6266c1cb808f1072348c3d69500a7d70f3c1e88e7103a2348a4e4c2fd061e085c2638149060a12d40a594fb27d62724123950b02f64884014843b0716544c6ac8d4f1ac6359c03191b3079e0f446b781d11a21544e0ff951711ed542e18282fd061e085ca7d89c9048e4fac2638149096a052ca8981ff2a1623dc01483890876545e485841f2a2b38f41118d92aa2735646a78d55044607f447b550ba7d607fc17e830f042e4fac4e494fb0a56131c25e84b508721134485950b2a0953be25e92ab871611324e4d3eb05fa0c3c10b94fb098e12d421c84490292052c4e481ff1216541420d838924423914767802900061604035852b030e0ea43eb83c9255527260a4814b1ad619644e48d5503fa242ca828389005214f429585330a72245c1d4808f29dd27262248d671ad605240a5817b244200a46b19505079627244cd808f0b860ffaa88d27f0109543e1a0836c921705240a58907121600a2a82d5050836105c6b155059ad6107c75953eb85fa0c3c10b94fb0292052c72693eb005205ec29595051d76542c76b85811ae605ec71080370a5654341d483c924de023c69d550d898e12d421c550b898e12d4a8384390751541e1fa83f303b1541617e830f042e05ec7108d7303f6131c25a83910876540c48353eb85fa0c3c10b94fb1ae6131c25a838908763aec9f595051c414fae726838b1dae16041c48ebb00724fac78081d11a760f4493753eb9c9a0e2c76b806b0b020e2475d83cf0a8e4fac2c0887d27ba3bbaa7dc4c7029212d40a5817d00520e241c5843b29f635cc75d8ed70072541c71081c3038a34ec78083e92a1315cc937550787123aeca82c1fb1216540e20c8eeea9fb0e2475d855500720e2c76b81cb1a760f44a7e490587163b5c1c48ebb079e219448287dd011e0b4c69d950180be0212a7dc4b5098e0e2421d94fb29f153fe8fc8864a9f712d42638389087607f448594fb1ac6105c6b554fb871253eaa7ec05f227553e61c494f903fe242ca7dc41f08363acaa7cd4f31aa953de6bb8d730a860bf418782171ab60524182814b1ab2092411288f703fa35540bd92210052358c1c58d6700d60f3c44f48f78292052c47b88f5005153d60fe8d54a9e707046af54f18156054aa77c5c303b205ec01481950a7d17be2f785fb0a7d53b626791c10e5d4c861dd80df264153ae19e82ab06da20964088824a9d31ca42ea84c8a9cf05fc0be8246a9cb1344a0454e3824a04ac01454e189ca1c842688804a9bf07ac12654dd8bf217b429f54db8d321a8429f54d98a5e148c3545179869245e2a6bc4bf0972122222ac8b7233a0d3ca50815d0c3202f422a54d586aa0d8c3c54f6f87960f8c7b754d3835e092aa68c0cf078a113a40bc71f102d081618d82510409533e2b3819ea99b190c12554cb86c2093e36784f70eb1092e12783030495532606a86350499531e3b386cf1fb5531636783aaa98701e41e3420583c20812a60c1af05a152fe3b694bd8c6652ca40bc8170e5d52ee0d794b9835a0922a5bc55d033d52d63d084aaa9670d8439e54b18d6e2fa2a57c68d190d526e26d949aa95b18640d08353049152ae23680f8a9530f1430b54a7866247c2a52c7eb215e0b32a51c61b29430d3c2768748a93f0984155549d8822027aa1fc0fb287d526e3be91f0a5ef14bc97b549989a61cbaa4bc7210d6e098440e8746a92b07d413d5493857a01ec9035491817a4842a47c4fb114d52363688758a9171fb440782aa8ffb1f4c3fe54898c361d12a43c1af049109f6130827ca90b1fac227517989ca45e2a41c1e104a60812398c4d30e61520617981f504f951fe31a80d508a151f63ba947b8d3a1ceaa3cc4110196027aa3bc1b9256d)))) (q (q (ReplayFast.packedGroup 6 0x360c6bd8ea11c524364a15805d00b23c7c7298dab057e4f026e5cd7f1c5a4364a15805f00b23c8c77184491b59360e0a5814924420e244168d831c624364a15805d1d0136fe7618ecb105a3b1a4d7c13b010626bc37d86f91b7e350c6a5882d1a8d36fe041813b135e1be437d86f300664d146e5882f23de496c43c93771b7e491432d936d1bfe3c9c24b8ef69e4f3c9c76f536d80ba02126dfc13b010626bc9a28dcb23de21e49bb86f90df615cc6df4f27897a130c76d8ee31dce39043a6867b114936fe0418f2727d636fa9a2c03327453c9e7918f27105a3c7a77bc05f070526be77b87a705a647bc43e85a5135e494277bd36d0a8e372c8f788790b4a4ddc9289505257e196c2ba8e911bfe359c76d8ee31c8250a415f93e51b2d37fe6b58ef3285211246cd4dcb80660e443a892e51b96357c90e8e909b9702146e5805d1ca64d146dd4dcb810a017c0a08149029605f40e08dff1b96015477b4dff828e524c08482911bfd4db66888d2726da15b42b885751a8e347c15f920b0382087468d81fb283249e43ee8837135d4db601c85470292168c45088791a3247bc90d92e51f2e350c68d8291009e0432798c65b1a653bde1c58028935f15d42b985710ade151c2cc86470cb626bc6998033264a0e5c20a8ef70abe3a04791936d1e613a062af867b105a3c9c72d8de58b9e4a026dfcee31dce20b476f49af871636fc4d78d2f1dc63b9c99286fd1dbd04ee09d8e5e9b7f0e241c58400827704ec7388149028e36fc099813105460af41608e351d023794a8394f50df24b6ca82805d10f2348c8f795009bcb130c25e848507163a0437c81490296542c014817b1c12152496d805d00c6348c0728d8c9b7f3794a8189bd1b7d542e1f58e6caa0f0fc41f28d23008e3992a81cde52a06010c6dfc13f1b7d540ea818de4aa0b15c437c85a2aa0705046915501808e010c73287511b7d53d62a385491cca014c70452b5832e08424dec149020d14ee0a4814b0a764ad2482d21d1066214c20c83e108c504ee6ad84c7029212d40a594f5027600a41c48e651cda10d420c89bc8277356c0bd8e09006e0bf418782110a7205f4a7a80830aae24141e485c30c224964a8383f91cd2348c02f813b0f4a0212482c17b05fa0c3c10885390aae2414308935924b153f60728450a9f70fe49ac413b82fa38d403585810292051c92d937d262a0e0c6f28e8108e604ec1608e5e8a6305240a58530a9f314b430a54f5a9ea39946ad808b1a4639b4a7983e70056051c0278e0927f620e43d680850282017472f8de5292638d29cac79b0a4124163338e848107241404193951cca53d60288dbf008e050c69153958106356c73a8905272a08047048045009e348ca79c1431b7d4e5625a84c7072210ec0418d5b1cea107c17e830f042e2c1297dc4bd0899020e04182fd061e085c48293951d764bec69d804529ea12d4263843b1ae63bbc20c8b04a5f7020c48293951d7600ac6b994f31c42013c97d54f39f2e1f7441b94f327f63bbaa79c3e31ddd4e560238d3b00a24bee0a18dd48107241417e830f042e020ca7984b5008e131c21d9395008e07fc97d54f385fa0c3c10b8905010653cc9ca54f7812602b2a79c1ff05fa0c3c10b84c7096a10e4699841b16094e5626384b51a22011c022843b29ea4beea828b0492574e541cb408392564bec6b3808127d6020a97dc92b120a4bec1eb8d6aa5f700ac02f80850f4e47bc90d94f31aaa153c97d54f3805605240a592211ac61534a828396a5f753d492b8d54a55f017c32b854307ba15cc957492b8102020c49592fb08363b3c9f5c44901d14bee26384b508720bf4187821724e307fc58249c987de1124769492b898e12d421c892b03fe020448282fd061e085c1d789c924e20f5c2018af8a4e3017c1d780810292052c775865727be0f740018af924420ffa4e4c05f0836541477580530cae4f7c001492b81062414495854f27ae1f6c3d881ff00562724056800922760204074844915a30f6c1f68ece9393153c015841b2a0a27241e483f32276017c76749c9882a1d6a495c08303fe241417e830f042e131c0a484b5029624ac910804f0322073c21d89c915a237b60818dc29393107c744492b83fe0bf418782171392131c25a84390006196458586651c6124661cb890ba4f60212041c30f060a020c06a824c910f37b47448883857a4b3a438cdb70292051c09e8e0d1bbe205615e81308107241440a94f510e2193444380831a36220c4858e049107205444380831256346c48288710c9a53d401589192416220c0e48e0c910700ac68d81dd1c3a0af46ef805b110602141f4813d1c2201446db48838a8619342e587a7110617ac4e4c41b000524662b685950b12385470e805f0a860f7495740838a9e24ac4438905102a21c432685cb29ea061c3ed88850bd6106c699892b120a205443885cb29ea19342a781870fb622142f5841b10061f7412c82251c8a54140b994f5120a00ac17e830f042e131c25e80511b9e112c4e480a501060f241f9942b1dd5020e48c8afd01fa020c3cc49c98cda0724748492b910e241440a887129ea00ac6aa8d110a9e495c3eb886b1256356449ec05d25d524ae3268d550a9e00ac92b921b10f224ac6b781c91abd24ae2b783f10b41221e045890490e338942a78d77030e1f7441b8871008e) (q (ReplayFast.packedGroup 6 0x356276fc13b001203fc4cd8083098e0c3c17e84b5005a49b40c18e8104223b7c21a8eaf26ba4fe475f4edf9e3e49b417e830f03060844582838905fa0c3c0c182110276020c00480ff1336155c0a4814b278600a40be85391202170c3079301005a3904773805d0e6644ec2a98edea7870bf4187818304220e7c57d41858fb20612980c02d00be1ffa936c13b001203fc4cd8083098e0c3c17e84bd096a130c93682112576017c016855727f2021471287a50b9e19849ae925b27bd49b609d800901fe266c93681cf1d1949b6016805f24da04ec00480ff133607140e78f9f1c713c7e09d8083001203fc4cd81fb1e3e1e9492d930127854fee3298462a787131c25e84b509864aec70681c927854f7e307925927824f0e7cf8e04a7830e242c1814905fa12d418584c3029605f49408029073e4f0c2e3530183e6131c0a484bd096a052c910843524ff4d742254f1f8276002407f899b284a017c02e8e4103923a324cdc149029635bc69b8eeb1da600b41eb805f1e3e266c0fd8e1d24423adc6e8cdd10f4e02126e8d1ef0729266e6b78d371dd63b4c78f83d7098e052425a814b24fe38740bd9221086a0ffc57c899b0052013c0cb8dd102062eca93fc05f07ae00b43ff4f1f80be0f5c01681490296106475b92211c3a1ffe98d913a81ff002407f87ff1a6e3c7c0a58149071605f401480510286374278fc13b00121ffc69b80ff1d6e052c0a4838b02fa00a40158d6f1dd63a0470e81c11d293a061f193de8fff052c0a4838b01fe05f40148083061e0bf418584c30aae1ffc2e786612502071410886110c1e49641cf9331215e1b2434a86848fff03fc0e487fe91130f9c1f68eb28fff020c3ff86671d511ffe6af8e91098e12d43ff843501fe3a2420c813b1112194c74e488982760c3c17e81c5042222245854dcf84221492445d41d0f4d22260fd8e0c90e313b4a1347ff829605241c580ff02fa00a409d830f05fa0c2c91083f300a208442e487ff03920a5c6af888903f621c2444cded159d200606a920a8fff03fc2e4814b02920e2c0be802900a20fb40a18dce8b93072469340ff827605240a580ff1a2234cc68f85c927d634fc112857b0ca6222c9108d1b006e07ec12c88010ffe486c444930124ad222e69983df1a5517269f580ff1a3e34cc68893c102760c3c0a482fd060a052c1248d3f044a194c2e4922107e6084468d81fb157517266998d11098e12d421a8d2b08322d842e18b7081ff04ec9e080830aae0e2c263830f02920bf425a814b01fe356402e85c9111610d49d180850f4a21ac97593fb1aed222e2e480ff1ab2017409d8149029648849f58f311aee188e042927f25d5172607f83ed1ad503fe07f85c907da39122e4c0ff07164f042e493eb0106155c31183ed1de5188e02e82fd061e052c0a4922104220f24016813b060a051c30c82250af64bac12487e30fca486c42986230ca63eac1b3816f0a023a04232462382960524910800303f6061447b810300a2373a2e4c13b0106131c25a84351e3e50aca49805d044a4bac3f187e52436200c2e4862307c63e5c00146239d66384432994048b93017497587e5111615ec1128149097a12d40a5814702f600a42e486470cce3eac1b3850b02dd17262ab818d0c221724311865307ce3acaa49ce4507c638f2a15cef307c63afa78fc0830aae0c3c0a482fd02964fea07fc13b2782020c2ab838b098e0c3c0a482fd096a052c07f84351e3e4fee2e786610c2208440bd818d00514f0e34a86850e061cea78fc02d071605240a58f1f02f600a402793fb00ba02143d387a523de21ac9758ef31d7e375c20c93c2a7f73c7c0a58149071605ec014804f1b77050c6dd4f1f805a3c7c7228e3d1c0a4f7e7cb91e727f53c7e016805d010a1e9c3d2921b10d64bac7128f971d7d03fe09d93c10b0e0e2c041830f02920bf40a5922107e608449f580ff00ba3c7a07fc14b029248842ab80ff1e3f39147288e050ca607ec57e86671cb503fe01680850f52214c3d2886b0f4e486c0a58149244205d49758e2503f644ec0c289031202154c01481d51e3e01443868dd70b8e03fc3238793014a118c77953c1801204ec6b78d371dd639249e093eb1e094f0602e802d0292052c329822525d61f943f4880305a6096404281fb07c638749108eb69beb220c6fa53a3805a00cc6b153458e1e1c3439d4f31806200b46aa4f2787ce0f6c7574e81882a0e92714ce2907d20fbc7594e299a660f84695400980120fc41f58d329bff3abc6c18e109bbf54247574dcb8a6a18526dfd41f2489360e02f93de935f131c25e844a902b01ac44f40098276020c187814905fa052c4d780091a2234ac2b092210422346ca0c942b243634fc43c85cf102a1bec6a18d4b0e66198c30748159e621692004c13b1b0600246b188150b4a196c7594815805a21e443e921b05a650640428e1100ba3a240e08e3c801304ec041830f02920bf40a59221042200246aa85490062205443c921b031209cc0a081431aa635446d5c051255120562d2865b1ad500262b0800902960524910881505a621f42d2865b000520560168149028e02140a0805d1c1a377c40a8e04801300b40fd941921b250ac3ed87dd2436002402f87b105a621e405685a5082a191c32d86111bfe173c76d4d838276020c0a4814b0df61be46df92211b96) (ReplayFast.packedGroup 6 0x3aec2348f011c9a4c74111850d034e096c12c818904c20c6c19e81f50a2a13443df81529e0305240a5817d00fe00a275dcdd50c8e196c7808f1b0e1e4cc22bec06d1c4200c473a878f1b46016404287a524b646cc937908f076639342be8f1308e63c6478d82bf24e937560368e211d76155401f84b5098e10cc3c78da3010635cc0a5910f1a760f8c02c808521b21e9c0f991ef01760124a0b8dd4a21f0c3c17e814b0082084c05d50d98aaa00fc6fcd27d24ad01b60418d730292052c0bd804b21b23934887806d244200a475d838b1dae37e40708d3b234f00cc9994df9810635cc0a5804b098e0524036817b29de00a2036cdf9098e12f4226806d1a7643647268df91dae443c9f98057010a00bc97f8dd49bf301f46fc8073028234ea887d10f07da34ea887d10f00e63b5c1ea81d11e01443e0418d73009605ec0a4814b244200a41c58ebb07963b5a86cc4c7097a436403b91a6a1b3020c6b9804b02f6131c0a484bd029600a41c5844d0f1f020c0718d72810702843c78da30106436494a4083810647e469d84c7096a028421c83c907c60ec475d50d98106436478081cf1d3143668fc8d3b005a017404287a524b621ac3d391ef01061e3c6d18149029615d490e934b1d76488403c80751dae4cfc6fc4083a3f234ec016878f1a1e388493f8f0107de15240418e4d00ba506c04290d9221d020e3c78da3014201dc041527f8f1e368c050927f252b393403b8008a4ff388493f8ebb252a131c25a80a108720f243ad5295a3f234ec02e855b005a131c25a80a1087202143d2925b252a0ea40088082a52b0fcc7cf8ed6a4ff47e469d802d1d0239d28fcc78f1b4602848fc478f898e02843c78d3b097a02f4226807301051e3e05e84c7014212f43c78009234f01fc226478f81421e3c26384b508720f241f783e31e021d6c75d478f81260164726878f1bf200b4a1487a50182088c73a478f9c9a00b402c83ed28521e9c3d291ef24b63e7c76b91a710d64d2c151878ea34f14342ba857f1e023c643f583f3252a3aea3c7c7a524b605240a38f9f1dae01f4098411d846615ec8d340c182ea4d9443581ab034e030428c811d0f1d46261f78575231148c6276815ca3f301b404149c987ae2722787d2e9072d150e2a185a09b7f38a46df8eb29d5f39b477992eb1c8937ee0a08dfa9c2b135c195872e9b63467c1b64d6387aa48c26aac4ed2306466c9244d4f87ae4fe268dc0091336033c68a4d11844a4c64975499b817a03a2498c149005e3cc49f18d508a6300fc2aa8d1b1f2d14a6294852b005104ee031931280130024298813b038e3a4209dc0090a6205f46b1813b0292052c4cd81cb038624c46888eb71c3a3b4c20c803903f6155492b83cb1a37479c1cb4d11898e12f425a84c30cb6344468d921d252620e42b9879b28324aea68dceaf1c2215cca0c854923f134461ea83e11d5d266e0048531038e357a498c38b1aa923dea0c88a3a8261f6a298cd1113360bf41878d1b042223dc004813b01060c141238d4f1262369c70a8f1f006e07ec78794190fb61f743d888370a624874a8a45318ac2011c04783a9082a53dc6cb80470a62358c2b083f51202228c3318db09e1f367c1118e489147173c3078645122e196c12a845d11463c3a78fce050446362270ac4c7097a155c9ae9259091a1132498c13b1a9e0c14187824713360bf468d8211001224c429588f503f602ac70a892d091a4962498c0091262358e0a4814b0712011c014493191ee266c00484c7029212d40a584351262355604580289a9f0c3c4cd82fd1a36084447b80090276020c2638149097a12d40a58d671ab2353c1c584511e3e00a402384351ac635549ae843d1add3c7e04184bd098e002447b8305061e091c4cd8d671a3604ec6ac8d4f0446114417e82110a56023c493848d1aab131c25a84351ac64d741f08d6e9a9718d41244d43898e0ebc97d4d1b8012131c0a484bd029605ec022802907161134688c0e5001124c61c580090276359c757841901ca0e2c720830f060a091c6cb8223126123de00481490296266c767838b11ee05ec022802891ef39146b5800902760c3c17e83050422000c0fd80e5048e366c111808b11ed266e1d780090fff131c25e80e5089903fe1d789ae8013344469980ff1d9e017c6a1813b1ad600244cd8d1b266639140e287ff0005346e07f8d1115a234ca688c0830276002407f899b098e0c3c0a482fd097a052c68d84151a22350c225935d0422488479381c51a96106475793331c79352e6b393331ab1350e0a4814b1e6248849d14d119a36105409d800901fe266c04184c7061e052417e84bd0296344420c8d2b2442084493f4d1b810604ec00480ff1336155c2638149096a052c6aa8d111a5e3c7c68d9221086a34ac01c83cb135e173c330860d1a961ccc6a18551072e20bc92d8f9f038a347a980c0d501d13c7e6aa80ff098e12f422582fd061e060c1088d11027607ec041800901fe266c2ab81490296173c330858326ba183c92c93c107123b7c1cf890d00513b7e17e84b50b8e4d140ea4d5581fe2b4409d800901fe266c76f8d6700be05240a58f1f1aaa48849d18d6324db02143d391ef26360e5a78fc05f0106155c09d830f05fa060c0188211010a1e9c3d287a923de496c42993fd1ac64fec6bb85cf0cc24d7430793c11f3e))) (q (ReplayFast.packedGroup 6 0x1b423d823107924c24714823108f601b41e493091d6e0f8c775423184621fbc72487b31da60e642c08622873308c43f78e4900ba11ec1cc8eb7006602040368751010a38743d38563041a067c8f781db051e4b9478447b384621fbc724805d08f639c41cc8eb7006601b40a587b3002201e43a88d9f010a38743d387a5041a47bc43580bb263a105496847b3871608c423d814902961ecc70e881582f6012c01447b388f61fbc1188e4900ba0e643d98eb68fdf08c423d81470fde0e2c78088151d2a016c6fa4815846211ec1cc8eb70fde0e2c780804b1c3a1ece2aa87b28fdf0e6475b803300da052c769805f0fde3874106804b0176105493647ef87323adc2aa805f0f6700cc3f7475187323adc2aa80330296021486c87a703e647bca0a80ba873301b412dc561009a4ed2118c47b010201b40a5823104b600ac0198031126202ec10687b284b708c441f847b04b60e64439838b1e020134759439988f620fc12d838b07323c040268049110d0e6641f823104b620540a4814b073248840018ef31cda39142a4875087330e64732481580ae01fc03c8e6d102a3912439ce4500ba39b422488159b365444439475180ba227a1ccc0811de615bc3288e4500ba36fa12dc83f0a8e08c493b85472512021412d84491de64ddc736425b80b2366a118c83f08f6220c40a8011009a01240258231135e196c1cc8449110e151c9449377248a16947128dd70ae21bcc7918e9d057e4a8410e8751106620e4401879b04b606241b39218910f051c6e4813d110d0e6632d804d009601241c5806d073238446e48d930a92016404287a705a6486c43e81890b4209e42b8856f1d863b1c6868ebe8733196c1cc8147107247bc3d68879010a491402c805b0ae2361c6d682c9259d34362e7867b0abe4a024d7c47b110620540268e6529ea038c6c680590fdf49dc042423188f6205402488830462021402e8dba846311ec40a804b009a005c441883f01420b4c43e89af0fde017411847ef85a621f43d391ef071601b471a8e3d1be6196c2e7858d25ca491472985710abe395c33d853e846315243d3921b0312219419082d310fa1e944358fff2312492c686864f03c208c43f749af9c22382470285470cb615d42d04815910620fc1c5847b00da05240a58f01135e10542188d0f1aa202143d387a523de21ac6a992551c2238f40bd8873005201e440a4d518292052c02b805d005205ec7024d0f88f6220c4d7883f07163c04687806d086210543d382d323de21f46a992551ffe38f24d7c83f07163c04441847b029602ec0f989af10ca1f741698d0f810a017402c80e31b1526be036814b017608340f9838b1e023824702865b00ba15d468880851c4a1e94169886b10fa21cc92289ae910720fc1c5847b010201b40158033006200bc78093b7110526be2248814910738446e48563041a067c14681da907f11ec03689af0b9e20fc441802b006600c40178d510cb6343c2188dff1b92158c106819f051a3a22687c14b1a1d3546036814b1262343e05d820d26e23842441c8832a123b3a441c8831a1e1e9c042805f00b2038c6cb4d0f80da131c25e84b50986052c8f7921b1a1e377c92a8415017607cc10688652a124aea687d3b700d9220e03685cf016602d40258049009a051c68787a7010a017c02e805b1c8237bc4418e8c9a1f01b490d8d0f1b9237fc70886470a92062430882790abe3b0a687d1ef073120fe036814b1cd2017c2b9883f010a1e9c16991ef243621f46a88d5301760134a7a8e650b424afc97286470de639f48528d0e9aa710542188e6d24aa39926a8c06d03e608344328e08907f052c41f49c983e602ea498c4311d6520560a58d93102a362241fc02b006600c47328e09102b10c410680ba8c4700ac937447b801237547108077107e393423d8d591c824fe4728447b8012388403b883f1baa3934311807512624e8c016802f1ab6359c23d8d771aa220542a28d5f26ea35ea498c5750012015c04287a510d6492c498822524de39a2498c00900ea37ea311c00900ae39c46b78e491e0a00b4311483f8012388403b8dd5139220fc7698d6f1c9200b4999483f9baa38844e4800900ae004441f87e905a624c4042483f9baa388473a89c91aa601b42e7800900ea01dc02b801f00420bf425a8d7f0ae649bc1da93a3005a20fc2b08d5b1ad611ec429865b0b163a6408793b908c535fe6ea8e211aa601b4004807500ee39046f792cb1dc6162c74c8ee69aa7033400449c993923bac1ee8ece88f735bc6a98d591afe0f7423d4e758012004473a8931805a24c46af4e7580123754710807700da198c7738ebb1cea4ccc7244eef9dae3a640874ed7897a0c1418584c30d0a1ccc3ac4ebb8ae60f749374e998b9e1d3433186449c9b39341ee8e7587ae3baa726ced307de3b3a710cdd5275137ce7248e5126ee38f26eac0810012368e03c80e88107366c6f98d6b1c8a368c01680930446020a6d1c085285224c26b9d1eb0e5d34ee37182d48a5305240a585289a1f0bf425a85250c22157c39d45378292052c29b853900511e3e07380088afb010c083408381821e92036ceef00da020c0738d7280db34ec1f68e990296020c6b98dd5009a0c3c03682fd042602ec20a8e211cea1e3c6d1805900620e2468780850f4e1e943d4921b10d6200c429857d1dae) (q (ReplayFast.packedGroup 6 0x34fa6cdc76f114d365e27d836301a61d74a4289bc9b2753146c6c78d0d59362e09693349b1313642854d87916e1d1415285149aff0c0c17b82129af71144258850a9aef13ac08c815a9adf095492f4d6b89ce1c84282923910c218648ce929f1acf02f40ae4d5f88121374305843891270d244494d5b86b23f4a6acc4ff06c61d626a9c69d0e71351e31887b69a870c2417c818b042534fe124824d013250ea697c33327a2510a693c4d702a5348e31e86cd0ea9347e08b81569a37054c3e488b50e5d3466305873e9a2b18dc29f4d0f8f460572686c3610c661d5a568c6cd260927261b184ff0f6e1d643159304937b0d8c96a49af809608340cf4429885210b4264490b8abe3792159c5730066151c15992bf092e4bcc9c142b380664a22158c2b305e20ac2444c04926724f32439c05d249516762a393250df6167240ad21b24e51ffe02883ac8f67156c246414b8292052c40a46238abe4b9a2e4c5710dea168a21ec27903110e66035935484634e5c0d5402180da131c1878149097a0c140a580210f66346c69182311a2a34cc21e87ff1a5e0e2c9a08d2b07be172468f82470446188c4398927073200a2439c0210f661ffc697843d00da0c14118830f0b92091c6918d151a3e088c311838b0292052c49983bf0051188e26384bd0c4611422e4c0210f66172421e47ff8462350a21ec7b3004234cc1188d151a46346c0368d370cb60fac21e8d2f080601942b99309076a4d84695443d80421ecc6998d3707d6348c32d82311a2a346c036814b07161ffc7808d1f044610f49268d2b0fca10c440180bb107f07cc12c47ff9a6634dc1f58d230cb6346c008804d009234ac2028d19087a349c68f8c83252215c42b78d471a7e18d415f92a0846300843d982308ea315543a8453b8aaa00fc29d47b38f6601cc3c747ef816e18323d9c7ff004226bc68d47a980d621ca3a8c03f137914ee972827927a508c60718d1a81ff039c0ea4083807e155492b402180422b4407f823100da131c18784bd060a0e2c7808083001201e412383998fde1142041c021079201b498488888043020c4d7802081070084071838b01fe3c04041805d00b2362a041c305071603fc780830f048e0e640a581490ea200a40bd85370a760084118806d2682020c33087a91b2638f470882230062249c04283bb0b8a1e94765886b26564c742bf8ec68f5305ec118806d26820e2c07f8f01073200cc04287a70f4a47bc43587a90f6610549fe83971e3e41f23d9c0ff07163c04118806d268205ec3d48033010a1e9443585870732155c040814b017618340f98edf21b20eec78f81ab034e17142bf82a30dda38b23d4c14b1c0a1ea43d990d88ea30084118806d26820e2c07f8f0107320c3c182814b00ae01e412387ef1b4e020c10681cf017610547448033010a1e9c3d291ef10d60e5c41f850d0ea206ac72d483f80660e5c28685510356394a3f7c01f0b0e0e2c2ab85cf0cc2191429f83bf1392171a041c7ef01063acc75780332a211fbe0a58e251d7e00c486c808503e61e9c05d91ef27fd020e0a58653010607cc05d84150f524bac9ed87e48f53381471e803112164ff2041cd111c0a436471e40219baa03fc1cc8d0f0012020c3d48057003e008403682310aae359c01680850f4a21ac9d480771c824bac76d85cf0cc2160c30687ef0a7d020e02b80211d9e3c0403e807901063a423d4c4150012020441f8da30012015c6878399046201b46b38d0d005a02143d488531aa520fe92c84150012015c6878399046201b41f98d67005a02143d287a910d6214c6a98583275201dc03a8e411bde3b9c41f93231dc5354e9fd8eda9a1f08c4687802d1aa63cc40e78d5e9a1f343c6a9c3af135d3546010928a8fdf1fbc2e782fd096a3b5c3a6810e9a1f00241d793a900ea01dc02f80850f4a496c02f9333076611dc6f04d0d803e00842ab85cf0cc2160c29f85c70fde272625e83050616130c363875928021a123f7c4c7097a1fbc32249bd872e479c92b49af898e12f4498c0e3089920fe26384bd1d321fbe06e844c873303fc1cc47b3882a27221ccc9bd29e503fe0088009009a0e6473280ff07c639b207fc399046203fc0e48e5e81ff0e6407f8e6900220024015823100da38d43118e7927e2038c6c646238b0e0044004830f060a1fbc224824681ff0044004839900da08c402f8e5f039238d407f85830fde08744394399805608c41cc87b3107e188c0e48e8d27da3a72443c0e3001120fe03682310f66162425e84c7002200243f78245073211323d9c7b307320044004806d04620c3c182883f0b061fbc441c0d5048d20fe0088009009a38f472083d100564fb472847b38022002402683991e4e0684025806d0462155c040883f07fa173c33085831dbe1eca439c581216520fe015805d010a1e94435925b25d63e7c76d4623802200240268f268733004400482310c4601742c3804b00920134015806d11120e6441f8db7010a43643d387a503e647bc43593fd25d610549ae8dd6907f0134444805d005602143d387a523de21ac9759417009601b428685550356389410e87ef802e00642ab82fd096a173c330853f0c8a3bbc3d9c60d0172183a311c1430c451d4633393908c4708c400880090c4601240e48dc28c47004400480491b7511ee07184508733050c6e442318102) (ReplayFast.packedGroup 6 0x189ca8f541d86b65072765c2651d951ef643c859e828b1f3c3de8144aa87075c0ee8071241555061a38b4aaa7f03cc083553d8046041aa9dd44b11821f4c6bb5475916e372298cc34d0fee4c620d2c12d29e9068e0d281a328e954e603a81309dc70d1445b880d1dc614529b0c0fb26c154de27c8166aa6b16fc38d55338e421c7c6815531a35620c2a06c265281954be27e9348aa5b1644374552b8786112aa94c345069a309a140c8b70501549e3b29481291d54961ab876f06fd548e2e08672a9e31f24a78552186960d34555551d86ae5472a8fc4510c5a14fc2f78565086554763b786a6a937160ca4d5515a37e0db2a40c6372a294f360c19480a36b1c8c6ac87b709fe162c8da44a7894e0dfa140c3452799082619982810411546e0888da2a87f0ccc0cb943eaa33163c322551789f61cf43ac86371ddd545631e94daaa270ccc35086070e71544630c94a0aa1b0cac8d6550b877a113aa84cb91169628e46aa8b8caa0f16240ee5503822e3f5aa80c46b0d921a5c92c521da8e2487429f54f78e121e0a962c34f09da4b14a505427869e509aa7ac265059553ce8ce94029a370cac26b8d1a9e8f04fc7a352d1a5a2349aa78c8b5076d08261048314a9df199422754ed8b5614faa4dc5850eb952661dd949389ea112aa48c309042147ae27a91eaa913041c14b548181f60a5aa33c5850dd1345627d8d231a2a1cf2a30c4eb069e36dc09092c48f770cac3dd91ac850b0a1418a545b901a1efaa21c2650da20b32a1fc041042150ee46087d32805509e0f2824723ae02f430c9427246150be0cc8d2ea8570f242d152a183ba075c03892a0a85303ec14f5427a3365282a0ec12928b5506e3688d58a82f13a472b541583ca4f6aa09c35f235d4f6e1af93daa81b04b41675409822e0abaa02c49f19a54f7627a835d0dc64f72a01c4ed24914ffe269841b0e5d4ff68fe8486a7f30d8c3b386a6a7e70cf41b6489589fe0d8c44a53ed84ce03bc14b53e3863e1cb29efc6e30eb94f76318875ca7b718d490253d38c021dcc6a953d1a71205329e6c6b729114f2e3008d429dc73b8c3a253c389ea37ca9e0c6190e954ee60c58214a76f16fc20153b58d3e064c14e53af8c0608524e4c7b70c4a27229d1c3bd07f94e5e0f6921ca3d747ac2435393881e18dc2eb527787760ff28dad1b5021d225644a92771e091a9e31886a6a72313ec9a4537f8bfe1cfa9b8cedb11854d961dd844e9a7f0c041848d3ea0933724824815aa68b13f431a9344a6c3060c14e535586824e229a2c0df26914d060c09218a67f18cc3db5335a9425244918532f883e4472992c4ad28c14c761808296a6371ca40f48314a633361c11b52758da249d2989c5e303c2080a982d38923591a9e27d873c81b71d9c35340c781b6031a97dc5c10316075a979c4d70e5d3b8e179822d055936367718d8ca5d322ac39740dd81ba4dfa973c14904ce46ba970c4d706564b440a852d58b721a7c38b52d1a39e20c2102c20525771fd43e252b78d460a6294fc6a305354a561a08db11aed4a4e8cf815ca5170cfc1a08a38a513173c109527f86660c241428210a4fb0e3c2644895837e225403b89bca4ef4f9444a807b02cd49d627d8758a4e70c2417d830f236549be18482fb053149b660b811914b549661348684a4ab178c584523b84d21a5c91d524b81be480291cc6cf2725487620785d6a433099c01451f98d3e1c4a777c6e11ddd47ae25f844a8817102c20681f0a3cf013420251b3a38e4ebc18a50b3867e42ca8d0d1bf05d94626a2882b0a21f062c0ec50b3867a2d2a857c2690629429629385230dd941f674a829ea0230c548e381e90a7d3c4e1998f129fff01ec44a4fd383320852798d19f06d13c9e02683ac9e47008c09b4f1f9a8646ba78dc09d03e13c660cb82149e27084c784c28106293c1627f83630eb93c06349889b10ad3bce31f853e9ddf1b6c29f4ee783d24fda771c6d107553b7e19e91c09db71e841b64ed389d60572767c34102b93b2e1ad83149d8f062c6a182969d8707a42eb4ebf824213ac0ad4ebb8666062ca014eb78bc25262759c0a127353abe0c981dc9d3b07948ca4e998a7e1b540dd82cc9d2b0c2410c46d58d961b5429f4e918c4e18b429f4e8d83160772744c4f508a13a060f282129cfb0eec2454e798c5218bc29f4e75865650ba738c72124710ace1e782b28b3b0fc42ce439987aa0e6208ec0630239150e2ba85429cdb0c7ca764e6986425202732c3d526a9397e2b993dc9cb70f849494e57869a519a6cfc4091b3d17262a285c8887b154c21e4e5380623a02728c3232811393619994429c930174a064e45807e4f2a720c0632639098e0bc82628f2f05dc3cb41e382ee078a71ec3271bad37262768dc89b6f0d246db4e3589e24d22716c4f11b11354e19a8d529a4f0cac6934d2389f6348a714c4d92735389601f93fc9c430f9c9924e1d807a4b92708c06f2565368e27e8da2935f158c4d74e058aca1ffa6ffc38b1e0137ee198949a9beb0fe49974df380fe42ba6f7c053202137861a7919d116e13b46e4815b0d5e04442444ddf899a116c2824dd789aa53c26eac4d506da46fca784dc9869e1d1a6dfc32b09ae1f044558151287e20c26ddc1af256d36de27491a09b5b1b2c36a85ee9b4f13cc1ae87589b470d7c06f81669b3f4b8421a4d3f84ce))))) (q (q (q (ReplayFast.packedGroup 6 0x593a58ecb4114722d2cb3e8b84824309840908b1ca4db55fc9365655868e59528edc55723b55a362b386a4ad1733543468bcaad13159c35556878ac6067ab42c0f506294ed617393b4a8370d8ca0d824f026d03d616180f4ad0711241fd56818302009c00f813305a959fe303869b0e71555e0a38725238e555a138c4f7296503d607a868304e159f61308121868e0482b3dc55f0d5559e6454885ea27f44fc92a913cacef045caef55678692559aae3c3592b8d05161a484ed022e05140ad56758dae04caaeac3512ba9584e19883512c2559ce11990c2ace30c6413f5183984a33fc8c18aa8aba70d7cae9566f8552056ab31c6872cc559b60968da2acd715ec2bf8744acd30c641b75667863e1cbab32c41718ed598e3578710acb71b24b2d566188d61322b2fc6c908d61212b2ec6c90da651c2b2dc6d30bdd596610f82aaa4cb16449325657a8061adcb2ac7cf2ca72044a045651868e0d3c613564f83c20c843f6540984c25022accc5230ac6550aa29cbdd154a308467c959904c20d3c35b811728a559361a7953a8fe7292cb138be284071fcc3f68275040549568ed85cf2c1932d665a8cb91656179467d4cb5996a178492a4cb5996a2c9a68cc3371a31592e8d08e50904b4fcc41282b0ac93098419e93f3104a0ab2b23c3370d2a1ceab22c337062953b62db94ecac8708442e785630c1959061ae84fb2c6a18dc3ae51b586c61c940a391c7236a47c2b1fc49719c958f69948e50a36b17d48da563b901e1f0472856398bb208528f0d1e11ca158de1918103055f0abc728563589f614fc777863d0eb957ce1ab876b2be558ce9f995d3104158c68e68822ab8b0d4c19795c4ac5f4b3c954558b869e562ab16c26d059942d625690b4a6e30d0c9b8562b88de1a12a75c26129d5539e1af80df29cd58a6393826f0629589e5ef8d55174558968ce88b72669582e191960b19f5588e191960b18495816b028c22ac130984b0456218632580aab3c4e92acd587e1308ee2ac3b0eec201561b864a3adab0cc6030ce5585ea8a8e508d171a2c436561582f605f40eb56138eee575616f837e85e70bcc12f95d4ac231ddcaf9560f8f0257cab06c5230c894a6e08d929aac17040c8d6427791521efc19191ad04ee20c2b04c1032b670c8c26b95b32359573e08195ce9dc71c8435b8ee2ac0f56f45c75605ab7e3092ae7c3231a06573c8f091acac070d0c1b656018bfe11c2affc33d0686309aafecad12be31374af855fb8b8619caaebc1d72bae076aafcc4eb19d557de2ec865cabeb19ec37455f385d20dfaaf8c6050d3611c29efc35d27bd4ef626e873f0e7617cc30293bcabdf0d4416e837eabdb161c29f55eb89ba17fc9cd54838ec2351a95dc75f2835375ea4192bb1bad57a613087c71bad579ea948b4b06922e42af2c5c503b5578e1ac81af05ba578c3e988c11b92528435786192971578e16e834f09da48c40ad80bd02225776aee8d5aabc30d74368876b0eb1465e1a8876b0da2465a93ac35d24e9577e1a3880d233a0aac0ab81a1017a091aaeec3091b75576e31a94d2abb31d9ca0d55d7808a533aaeac2cd034208daadfd5bf2b75574e406851503be368c06f8111048e068415555d18ed61ab294dc3490d864a6c6db55cf984e3404130868d2b9b040c13f55cb86820da2ae4c26b0629571e8ce88b720920c2499a55c583ca473445d87cd266944fe30d913e8f77040c3dd55c38aba0852ae0c64b0e5d56fe3e488b5238556f626b8b8d2b42470aaddc4d71ca156e63e095b790464fca8e6c32b09ae1f0445591cca66b0d3c99a55b58f7e3942ad9c7c30f92202c45a827b0e5e060c2ec82129d7f0d1c75f51cd9a4e473439755b186da1a1ca9854518f820542157c7c3101609ea090c12109d60abca28815aab5f202c3e755ad8ab21a92ad5cd27014210daad4c1df0a29569e1a9837eab4b478413f55a389ae568645983731ca153c626b832b29e2349aacfc04b00920a5aacec761267d566ea0193291c795666a018cfcab2f51d441055958636080a779c6391de5006619a801929b6564e14d804f053156463b286acab1f13b41a7815aa4630d3c918558d808e10daa02d4051901562e1b6919f2805562631a9348996b17a465a558789fe037cac2c4090c861142ac1c3c1080550f6343943c884f0e44213558187764ff627a93fcaaf7037cabd557f8236045c54d557d8c3202f4125557b8c6a092aabcc55f0c1d4dc69b88748a93b07aca4e557782fe05f41245477837251dc03a824aaab70374aad55758f3a1972ab9c4f70eb955c6871908904023ec2ab7d451055555b6a50834f09da5042ab5c53d0a561a8aab4c5630c1d06ce0d9824aaacf1b0c3a5556584ca1a7c34b8e98a64f1ca499355638c76190429f55618a5a183a153c8b72a221c841a3919d116e48c415380bd0a2a077c126555f8252048c014555d85360a64027924eaab7092ca6f81b900510a9e1a484ed1b920a9c0ad50af8e4e42baaacc9bd0906113aaabc4dd0e7e17cc8da55558b8619c2aa9c4971709554624b8c58aa9f11b426442a5854a1fb2aa6c79f28830c6c1b749c588a2113c20794409387270c4e280288817102c21c554b94722e44a018b4aa09313b41a7919d116e4122a46c35d2919552614b85670535551e357848eaa8b0d6c166551f80fa04da313c40908a2) (q (ReplayFast.packedGroup 6 0xc9c0a956c986760c52955c2f7059d0e361c692aaa5d30c7c974401b8036004405d4adb9c7a2b6ab63d51502a5138e27284e709c62a8ab62c4bb08995b0e8e78730ad8301ec95951999b7e349c1849198ad7f0d0492e56bd9be6113ab5dc4bb098a1142b5cc4f5090d5ade03e83c6a407480c28256b58b2a14fab59c49d0936327a0f7c1ef0bad5abe34f96aead6341f41d356af833215aa90ec53f03d24872b56c523078d5aae19a8740ad531394a3756a788221132b52c30105ee0a62b51c31d06dd490e272834324855a660bd9698ad430d0c738569f897613142254ecb828e3b2a6eac3271ba954ae27a952aad3b1394282569b863a054ab4cc17f04255a5e2668c3ead2b508c21b569390b61b12b48cd252d1f05046f356858bb20082b3cc5950bdd58ee0fe81fb1f9558cead9866ca5330b9c1718786856b4a6415a519fa33e5102b17c4931899588e2498ccca0fb014c83e560b866a536c3a05335895a4cd2b03c4dd086549f6133927c9b97149c6e5527d861a09a493e41bf837e1212ae7c301053d1e8e0bd95ce82b3139c3d18158ac0b0ea400b853eab3f567c05d55fd816a00a2a7cc52329f1552e013853ea0230ccc8084f278c6213ec793954b26914cbe997912caa831f040a94af5988e38f457a4f279e4e18c46cb95409e4f18c4aa5808f0b8603a43368f270809579e29f95df804e04c2ae7c17d03a956f63e08e3cab6715841d24f278ac23c9aad7c2f7053d55d6133829eaaaf0d7436d962caa97034caa0c5010ede05ba949c41f15f1480e901815a9e130d049494287850e3c229c6c72504ca4e3283ec333009a014483e5533804e005c0835509878e14bc1c75453893a126c642543b87f6158430a4c49899e13346245431a33a492290cd1c724320c52a04d1ab05d94ef629785230d454ade0bd8181256d4cd6258844aa37b0c7c8de52f3893a2a5295bc53d0a564ada94fc31b06d948f62f48e6c893312646295211893a314a24cc499186946c614d867b2361476624991c9893a332a7afcf5f0286405a8d8d549253d460e249849d18b93c8e00d8f22a27f22dc8ce81e506b24cd27f6c34b2b653f7671e91bf28813f361b195569a33348c27d8d190be648f2771cfcd1cad375e1af96329a334ef4afe82f70eb12cae05585e51bad2c761a58d76901f051cb4281668ff355d445f47f38342509a3e3c1bb0c82092a150c2610646040ca0195af04f509de1a781172a6504860908bca84570cac3e088ab1a4e4bcc0509638843f46c43e6412182d2087c27d83570eb21abc356822b0fe604841508331152209dc1a5954084ef1abc60682612812203413b42a18d5e1f1c3fc8c25171e0d14a0482a11026128c3e992488ff356f43e3834b0d5e135cb0282a1ac765022090c6af06ae0ba412782a12be649b4197905b163a094c571812114451fce35684fb06ae1d64357822b291a57bc198832f0ff2581c27d948d0fc21fcc67f849719d11fce1a584fb291a1f8426b8e510f7e1f248ce88b51aee470c673422b954a2e2c1a5822b18420984a04880f0f822024b0583311fb908ae3f095ef19ca0cc46bb93292c15087e10f82dd05d205a411587f2900f395c8e48eb68f8f296c55391d9155108ae10f82dd05d205a43e38aab184e0984b2881170646573c1988277233a20349248157055612a428a81df04562e441a995de8f8f087c16e82e902d2514c0b482e905ba1f1c4038331165609847f64b2b866209841a481690e420ba416e8aa7064609dc35b919d116e3b8c28a954b0e8a077c1a980d52421201e40384ed2876395c8c19509064a135c1a982a72b69201e55395bf15511f1e16e8c0c84ef1efc4038fdc843f2cac13b8bcb06620dfc1a9833b02d2334410f8aab1722309c0818261022e1f1c1298b2d1a3232ec26a8e510f7e4674406943102ad1f1e80b962f20b5087e198837f06a60cec181816919a2087c27687c71a32579c72b88bb0f8244fc601960989aa3942af3d54b16de1f348d6c32302061354a28513f84c20cc47f6d4030f9a1f044048fdd8646040c728827f09961a1c39d47c7ad1e1f1c5a5810304a6042481147c796261d2c5bd421f8e42296c51c832304c2186c87582531446346454284d51ca258dc3df81830a2a08441098221043e038c2fa8fdd2a323fb213bccd1179605a413b82f7062e0bec19787c701aa093430c913f1a062aac613810304c2045c8d695df0f7d54ceab79402a27f1fe4a5084ed2c4a23043df96228f8f54ccaf3913f1a062e446138b2d020609840f087c7235909dea99837f06760d4c13b8d0315562e4461383250206098408b91ad0f7e56ce8ce880d0a2a055c11582aa84ef44fc13b8c2515522e3c276967884ef0c0cb0484ed2d22395caa5919d020609dcad95691917623043e096238fa64924b115609ac12296a89fc7f92d1e44fc612874b171d5a3e2768ac315c659e6a1d8e56a27f178c89f8b7a8e97186c276826106921c84129964f03c222ec3e6874a965757bc1a882f9062e0bec198832f02d22cacb37c1af11052caeb378b2b17c6292c5f08ad5168213b426b85e31cae484e8e4872e965759bc8758b2b0ff259e45969049242656d2b3cc25317224124b3c4b2b971e094c59547f994461fe4554566f99fa2a945ee960b20921efa3fcc4d72b42217a3a5c7f90e9659bc11b567d84c2) (ReplayFast.packedGroup 6 0x35b46e68d7c9bb71c9c3918ef11e2e373632d93e72d1936be2b487290e460a3c0c58f171afa10c430a4d81871a1ea402e92f11b311fc602e9425054636bc77d8d810cb602140178ddb051a26bc10d854310ee496c943847302361fc47004d99adfe162c2c6924d0e4e1c8c6cc8ee51da24b2c32d8df11b9a0b4c43e85c90b4a3b843798dd3851e5a326e6c07500ba50940428d69005e02649718dcc9677195c2a147e58b1a3b521c6d1a71c3a1ea40e78d911a72392c02e8e730e4e1c94776838d0fca3c1c2248ed5245e4ccc1518033005a00bc8e58eb91ae2374c786809905524fa46fb47e58e461c942bd822525d6194c7d587e506ce214c23385010f0e3c421c6c7a9039e39cc7258eed1c3a1ca418884c50e4e12ec18384b30e4605ec1238da12d7611341c682230b1a5bfc29f8eb90ac6159c0c98f03271e3c2c20b8b7316ea1a3459d51a78f52073c6c88d392e124b5c75c4e1d8f52073c70e91a71bed47fe1f38d38a34f073c6c881411a7138763d482e105ce073c7258d911a7239cc8ff8eb90066469c96b936d0716364469c805d0e521c9c0bd87a70f4a47bc43592eb1e0e163429f8e1d032a4aa46e952d787c63bb28d3cd391d72392c76a96f3234d47fe6f78e4b2e2e3b5402e8e732e3635c477683d7284a47fc3d28da124b64a1c23992d6ae375c5c76a8053071205ec7398eed07ae47fc6d08075013200a40778dd3005e4ccab8cc64d1a215c5eb7f858d1e0e07cc02e8e731a22194c77647f180ea03bc3f857158e4e1c9437386e908e60a8c90f56f98d6a3cca90fd21f250d57b63948727071657b2421c4491a811ea66c887a91d165bfc4218e8f278b161c0ed4e3b8e461bcc37a93bd1d45210e3d48e8b2dfe364469483af2e2a3a5c2c285831cc63a9cb7c87e910861eaa3d4cd9103b6364469497171d1e0f4471d8e630f52160c9e247a99cc638ec3d493c5a78a3a7a3d4c7a90cca3ab23d4c7290e4a191410e87a8ae2f1ca4393817b07165c5474b855d2bd95c566c8859903b55c4e3799250ae1b496c43f5707a84634b2b7cce3b1d3e5be4975570587ca0fac75a4d91ae0a3644b8381cd07ca3a2ab82d7052e195c4637c8ea6ae1f2cbc5c9825118d55c36b838d912e125c2eb8583d507c23ac2b85ced1079e3ad2b84c3c928455c1e0e881cd1d2d36460e681d11b223a5ab7cce8f00d638ea6c8c0e503860734b7c8e6310d638ec9268d90ae0b15a42464f9f9f3e39aab7cc1cd2df2398ab81ce7b0c9e39bab80c64f1cd6163473d56f990ee07340e181d12df23a5a70ec7290e4e05ecb7f853f1d72159c70e8f0aadff1ca4393817b071215a429f56fd8a96105c1c956f98e52131418984bb096605ecb7c838b2dfa15a493296feadfb38ec74585752dfa4912b7cd6f92e023a3c74585471cbe3a4ab80c7290e4e05ec1c485690a7e162cb7fcea70df21694b7ec65b1d255be67478e9f278a38eab79ced51d720f4469c4f0f8a8e15147624469882e15347878468adcf0cc4b7354fb80d608c2a3ec1fd24ad452e0318223046144ee3c082e52b4d44a622d85e11ae544962c1858f03b115462a88692a19715d42d142318aea08c2851c341063209841b48fed10413fc630d8e709f7f0cd426d947c90df21bc7c583e7229521be1e683db1f050ea61d491250e0e1c0c1e4886f1eee0f6c89487eb2df121be3d9912907a644ca1d4d1250e0e1c0c2dd83a91eee011ca7d43a98e061c1cb7c91250e0e1c0c1d4912907e61faa1d4c7030e0e017c1d4886f21950ea689287070dfe1c0c8a085bb0b8a17040e290eb2146154c018913b1f7e01349849133075244f432c81fd016e2bf2437c7070e0621bc4228f9e90df160498596f31fe221bc87556fb80620212b79c0752616057c0a19087205e0a8c90353d7828640ba892c7030e0e449437f914127ae3ddc71088390f5a00ccb79808500be016c89490630b8a1faab7cc14120c54f5e381870721d65bcc38386ff0e06450489285512266039c7df8419072620e43cd93d6a50f160494353d783a24f5c85156f38e0e1c0cb799124adef22ac70a5305863e4c12b7ac7c12a195bce1ef91329ec73d841e68f62a46f139c28292371b915bc658a85e9194d12de25b850aa05340a4b77c1431ee55bb619696a506fd129e19784a6add702dc10a56e986621ce2b73c77d0e755b96a86932902b55b8e72893291aed4a6e130929aadc3095ca204edb8686141476d88689a7f09a4ab18d3ea8af0c7c12b85e328ae5102b6fc777294d5b7634e96aaacff17fc3b084709a331d7c68c562b86621dec9bf475786c21d5aa72c31906d9510e3b287e0903b1c840f0881d1cad4bee16d9442a4970b9c97d4d6386be492a159c05f056501960328d62887b0cdcb3f403b807610f2a4ec32329c9036606c949c84df09bcb1553978c764e5ab6dc30f0042176417e8216adb300c4001488f80d6223a6b5c34f1ad5361e1a48d86818301840604817863e205a22ac4ed08a9525e1a49496a88f0ccca234d73899e35caa52c07d29495146a288822adaf126c61a56c7863a5b1ab14c1492c515506aa087cca85f1564a17553daa7a02eab51c493093631fa5a9c343067e0cf45a9537bad464dec41156d586864a7ab69c4fd01a64d22b3cc38b02fa59e267ac49319e95b4624e849316415b3e14c9407052d5b36194872cad97))) (q (ReplayFast.packedGroup 6 0x5e43f64dd9865a44ea6e9c2552451373626b881f1c29268e4d1838b0712023c1fe4dbd86561f0445593ff1a4d36be8e78e149b331a1c07d92e09b23028468d4d6187160e241f683db2285352638686a49a2f01048f345eb8b9e174c12645178cb2390428b85ea970f01641f7808496cf017c0188df88b4315242d049ab8652178c267872e8a631064298492b8cda085457e49198a92397a44cc5cf2c1a183244bd1f109b605ba421c03f270520fe26d96e68fe30cac8e08e148f6339ac23a8e828f530174b8c45978aea196c2cb47a5adfa1bec8f7887926f1159e37d8ea28a874b948ef85428a1b1314b6243dd81c636521c6c0e71ac10c4e39387250b260afc37441a9a4d634d41ee8ed0815b02b41ef83cd1da102b675883d31d69003644b88990f221ec400680ac832b19440318d10805f364401781c5032a06a42ca96ff062647fc1f487a4862734b475c83ef1d690656017819503823a4a0cac38d005e07040e2817b062614340d4859507265bfc2a0819503261ea43f886550b4221e48f785671d151fc675c8df70066105c02d89188f534aa474b8e8b1b8e195494841a9835200bc0e08e8e8acf00cc9cc450d805e070428685631d3514360d4802f038205ec74783938e521c9c1c596b486270e340d4802f03820714394872702f615b4b7f839306263b54781838b0ac614fa189c02f038a07040d4838d0ada5bfc6c8817b07260c4c39487270ade3a6c2b1853f07160ffc76e89ab0cc63ba2189c1a90e52131418984bb096605ec286865b0ae239ac7418e770716158c932450d835200bc0e287271ce63b5478186530716158c6f28f0687270e4c32c86551ce50e4e745850d0066105c495438d805e07046c88d28835300bc0e08d911a5200bc0e281a903823a5a147c65b0c9e39ea0d4c02f03525bfc2c987290e4e15a41c4928107ba15cc02f81c11cc63a7c75386511c764c3a0d4c02f03820acc745402f805e0e346c88d21035238fc3d48e37051e0acc721428f87160fa439484c5062612ec259817b051e396493285630ace393c72a86571c421bec9d5428f87d2151c01987270e4615c437c9505114221e46de91ef051a4b94b448e54835336440178d210f52014c0a081431bc64f846de402f871a364401781a91ba600bc6c8838d051e21dc0d48d3100d65c320d4c02f1b2234941c6828f10ee21ac9268d17089200bc6c88d411a9a36443d4802f1a4a0a3c43b886b25d60004112838d0ca206a41738d9910f6200c43c91ef0e1635149728d2d107e37ba0d4cd91071a15d401787a91a4a0a3c43b886b249a345c0d482a30fe2496c43c8dcd1a8a15145c38d3107260f241f29706872735141518daf1a9219dc1c591ef02ea1ca4393872302f6210cb7f853f1a5a158c1c08d3d10da337c2ee839290870a8c6d78d491a4a0c44183858d04923504421822507822d9a6d7c7270e4a54b25c3c72500d60f6498a928726863522421cd2506220c1c39282491a8208945cd86c3170d06a60d49087044a210c69847f19b221ea4017838d0de6373437d8d44851f36443d4802f1a4a0e342ba8729098a0c4c25d84b302f60a3c69683890ad236bc37987f11b9a35142a286f50b4235249328dd3a4d634d26e6c7270e46374a6d7c02f1b2234941c68d990fe216926ccc02f1b220e3459dc3eb1a691fc632d8d34851f3644017838d0aea0a3c2a18d448f4b0f8469a45438df64942147c38d0aea1ea43938723051e5c4cb46402f871a00bc2a183dd00ba499a2a1c02f10d621dc3f482d3071a15d43d487270e46150c2b487a52dfe15a41c48729098a0c4c25d84b302f636642a287f11cfe3b841f7865b24ca169437c8f2a8a87150c59d4da98df63b126cccd9907de168432d97009b331ca42628313097612cc7378ed11df249942c68efb1dea1bd4328859e96773c3c59d83ef07d23ad259dc5750b422cec733865b1d6900be02e838d005e0fbc1ee8d819cde493497589af9dea3b442248d9c8fe3151477c402f8f52150c3d4838d005e1fc44d7887d05a62cec02e87a9071a00bc3f8887725d649347608d9508924d4c7584b3b80664db24d7cf0f00ba4bac2ba934b054616842d1865b0de63be42e489af00664db43d391ef265926be39387251d92472c76047f18aea017473385470a8639fc3f886fb0b451fc6019941e8a871c9c391828f2d1100be1c687a90e5213143938313097612cc391817b071215a401785430fe2499474185c91cfe0a3cb46870b1d0d1fc62a196ff00ba39ac4d787f11cfd26be2a285c91d06162c73d8e651cdd1fc62b487270e461e9614786aa8a875bfc02e887724b6150c73d858d10fe39aa2a1ce491b1e21f4169805d010a00b40718d5c805f01741c685750f52073c97587f11dea196c2a1828f051a3c846ec8545005e165e2d090ab26d9150e02e92eb249a36a42b483890aea4d2c1518729098a0c4c25d84b30e4a05ec2cb8f2524ca3b743d294251af226bc78a854310ee496c943811b1bfa01d459d47a58f4a0b4c92d887d250e169423986f30dd5165e02e92eb249a36a4b7f87270e461abc96585971bfa01e459d8d79284a0b4c43e85c90b4a3c84379968c967701744d780991e2a48842a180ef10fa3764169936e8fe30e3492696ff0aea01749a587a90e4e1c8c2c58d99267a50943f88d81167617246d78ddb135e) (q (ReplayFast.packedGroup 6 0x23d460d47a9805e0fb43d48e4f1c4608942bd805d27de5bea3d4c653098a12cc43695ed0ab616dc21996650f5121b60178901124e07f41128e068fcf074c01787251c6e39bc7058e7b1a4a39dc2bd805d07da00c42e5854f0c964fc46c78079214e11ccb4787eb1d061f9c43689670dee1adc73f89b50ab257b24b3c9ad1836325a436c1752696259c6008bfd0fc61ac443647e783a6349402e87270e460a8c16c934b2b5a1f9c73f885b26d1306e2db95ec8f5300bc71f8ebd1a5a384c76081fd0f5110ee1cc870f0e461c94b4f8665087526960178e2703fa3c52450c70f0cce10ee1be878487330e6421d96f31dd1223e39387250b0a1b9a1ccc3991e223ab444781c91cb9223e1c48ead08763ba41cc8f11111e353439487270e4a228479485831d0e269429f8c1b1369353638384751e65306e23987270e4a1b9cb7c89ac934b00bc719855b0aae3b347248f1c914310ec30c969e911f0e64788843b1dd23ab40178e330392074c72e8d4d250e00c440ac8450f5a4db21ccc43b1dd200bc719854907b20e6479984750df200121ccc8151e5210ec7748ead111e0c4c72e843b1dd22054794802f1c6615241cc488f87b215cc0178e330a921bcc38085a31e5e21e443b921b24b600ec9be908f1bba380c6d980ef058201d444781371cba11cc0e38ef71a99205621d8ee907b215cc756872709761c9426088151cba163c45088a5057e071c38086f11a9a3cbc2398ef725de21d2450c43b1dd20f6425d84c11e66121423a8c7e902b0f640178e330a9201ac40a8f332a0a4bbc98a481580d600bc71983d90ae615242c597150de6432c96d88770546496cb73439987323bfa23cc55f0d4510eeb7e8f3309760c1c18684c118363b3421d8e03091211e46f98e5d05aa0aa45fb83e507ce3c442d38d4c8877306c7669293071201f4b7e8f33183610ec78885870e521c9c25d84b3102a14fc28589a4902b156479786f70b76321221dc02f1c663b3401f8ead0e4e1c8c2b886f907ca150c45092511e5e377443c829101de2054024967b0875306e6a885871e225bfcb7e8d510b2a161c60d802f1c663c442a48d851e65306e7998f110df2397425d8307061a1304701848905aa11e41548c1b027e501c3884d51adfa3ccc0178e33097613046a88f110a925814a82887710d636ac7018489259637cc72e4dabadfa3ccc6a88f11005e38cc2a496051b0b541443b886b10f2486c6c28d4d005e38cc7998f110a92541443c921b0062062413981431b5637726c2cead005e38cc0e38e5d1d0e4934a0c8db301c23612b02cd512dfe3c426a8c3892dfa3ab43948727097613042ad8d510a7e58141e38e2d091226940e99700934b009c75689a51d0e12744d682e10b820ba409889a712f6539c12a8926adfb1fac70196fd1e223ab40e981411a995c066a683ed1dfd5bf6b7e96ff87d63bfab7ecead2dfa35340e38e5d005e38cc2a496ff219621e490d8e8701ce50646c256ff9d5a1fac70187230de61bec797813f28663772b7ec7eb0282380aa03d4071bb9519e393872528cd5bce1e98efeadcf162c393872523961bc4239838307b20ea4788529387be3bfa21dcecd1e3a00bc7198311098a0bfc2598d85043210ec1009292aae70d5cab956c586120bec14b48f783f623daafec389016257f2b61d62f189d5ad61c485631bc95a361c4814b001137460198dd0a59b0054966568981a205bab39c31d27e55846410950ea4834904a53560d863e0db2902c35f240949ae36b926aaa5b13cc3aa54c18b7e19b2a53c31d2c050ad613082b4a83f0d44a0f547d85ae48aa97dc4e51cad3fc61a68ff0a22b0d5c97d4fe79fce59cc88a547b86a6475aa34c5c10ce150963b288a6a83f0b5c9fa53e9869e35da9f3c7810b7e1c6240ec34d10394f861989610a757035412553a78b7e19c29ccc20103f643fa9c1c02f000607f4737532d86224cb29bcc02f042142ae19690aa9f5b07f47d6536f869239c29a9c547007e4f62909d21329414d0e9648758a67b0d04b704e49a6a61f5c7245333816e485a996c02f04254c7619a947aa61f0c9c0ff815296570c9c59552fb86621d941bf52f188b639c2975c31f1d6d4b8e18c93f2a5af0c649f9882325231f04a4e526b85c25302901c32d240549a61b3816ea4cf3c9c3535265ab7a218a917c363049d47b68f6949ca4430d2cb71520385ca0dfa8ffc2612c6d268e16b89a2a3cf4c741bf51df866e180439c51cf85ee1a9a8e0c7650241469e3bd8601294d39d60f082531ce943e68d5950ea1570b5c9d34fd1863e4a52790c32d1e413ece19a829a9f5718c43374f2b9a863932792d157083e3f42790c26505ae0a6a787c31f27e53c36173818b05393b861ae92fa9dbb1354b714ec589b613cc3b1850a9d3f1aac38d4e65a1f242341008fb29cbf0d4c9344e598a9e51f272ac4db09de142a724c1fd0105390e07382149c770f6c1f883e72289380627b84c89ac30f341ec8f7c93470cb4a92438b89ce0d1c901438993460e2c1c48d611c0238ec1ef83eb228a074c88d4e3b9ac20e2c1c4914307ca45840e991269c03268c6b0838907a60f341ec914d03a644726b0cd6107160e247004e1d85461ba2700cdfd1ef20f4c7bd4dfd87be0f347c24d6187ce35826d7cdaf2a1937e6132833328d137c6b618e3c9bc70cbcaf94ddb82ee) (ReplayFast.packedGroup 6 0x37cc2ca807f07125aec3948727250215946a286fb0a860afc90545438cb608741f59278857f12ec26082be8a2f196c01784bb09820fbc57e81d90cda01fc6f9859508cb18d490582bf857e0af4244425d88f60fa40178e1f1dda3c0c69c86590a9e00c492b87d70fb621ac442880310a6097412c8367043a462c20a93471e0e11242c68da10a2e1194725850100fe482c17086ee88f70fa401e84c5096610e42a3847b1dda3c0c6b8865908362c2c9f5866c88f70fa423d865b0a8e00bc1f585428a8f00bc2a387a91c45151e0fe81fb1ae9150e9f5892a88f70ebc01780031de234d46b6854f0cae506447b87d72436087443588790866391c0be807f0b2a482c1c982e10aca228477c8571246510ce02e8d8087d300f401787290e4e1c8c2b0860f0c2a59e40ec403d805e0c4417f821126124cb2005c43b005e002c70f8eed1d72155401e81f307d234e41f190d916ce015c02c805b00ba3b546d08df71c960af42ca880087d30c4417f802f0493039c108403d8876002c75c8eed07be00f20fac66324a900f621d800b1d7200bc70f8eed007a0e64394872304923c1c3298c8303ea185420a8e251066214c9fd41f5887600bc70f8555007e1c7439187250abe17ec78592e5107239146388c8719121e6c0fa81f90e6206244548275295e1454642834905c22fd2124ceed005e387c2988d710e461c9433192550a4a10540708d3903b2374412280591b41002e01e8399005e1ca4391800b00063ad401f82491dea15bc32883e92e0a4d4c20a86150abe150c77c43e98ca200bc0018eb5007e07cc43287db2436200c43c937707d234d40e38e47044a0962124ceb5005e000c39487230e4a198c1248d3507d210cc0f9852524aa55e420a821d1df2389441791ef10d621e443985c908f33bec38288a088670fa4331802f000600fc39487230ea2219420a87dd0c1a20dc2af8e211df109260708195805e0c4426282ff09661c8c219400b807a0e640178311098a0bfc2598723032a0924005866301c210ce21a8dce81c30c44183843301c2071c12344338e461c94219925480170f8400580e70a99002e23d856f07c2151c01784791c561bec00581c7113e381a23cc7270e461c2c23c447b8ade0f8432d87290e4614c49a985a1082a21e490d808303e618542af847b01c25aea23dc03f0a8635f2124c399007a06541f085470cb600bc18884c505fe12cc3918249086a084429286630a9a15bc9bb8e5b10f211ec6ab454d805e389c2988d7884930e6401e8195073210ec10d83e10cb617643948311060e1c8c392854d1932326c12495192cde2fec1be83490fe230e22a6c663049111ee8f7884287bb0b849054249898a12ec23d421b805e07620cac65b005e384c2a4819503f6359410d8e3f049234b41f780310b2d092671f802f1c261524b82914b01c2365210dc02f1c2606540fd8d650436039c696421b82fa00bc709865b1b063ac41c9855f005e384c01883ef1b52169443e82d3170e0f720cac02f1c26152432d81951a5a0fbc01885971b06219471f8eb1243605f41c988790abe36a42d2419586220bfc017821b0422196c1248ec1038e38fc07081951b29092618882ff005e08443318433038e0922219c7230e4a02dc44c42499c7e00bc709854906220c1c10e824708923ac4b8594fa8437196c10d8d2d2e0a0c441838afd0cc6071c7608e3f0492089455d421b805e384c1f7803115fa2194331921b1d8221e42b785a0807b10ec1cc802f0622131417f84b30e461c941098433007a3ad47098eb91d7a196c0b9854f03fa15342b5870b0f4a2c045818af912062bfc2ee841b1aca086c0ec8d2d062600c476488650ae21ac49ca421b838e086a3d2d7051d71153675c970507123ae40178e131d7a07f42a78eb50cb612cc262843306220bfc10987290e4e2be457e8901083619b429f91251aca4a0410dc0e11c7e452c6ca403d89661314219843b073200bc10d854d007a15ac43687e50cae1e940018ef9270600fc432921b0df61ef23d2c7e5005e0f843f387a51c551f961c4802f06220bfc10987290e4e387c77681fd082e196457c8b0b120e0f2c33687e50a7d21b61c484b3098a10cc017831105fe084c39487270ada14fc4368e1f1dda07f420b890690db05f42ba97051c8e105c4cb403d873210ec10d84b3098a10cc017831105fe084c385886d007a15c42ba97051142105c57c81fd1c5e0c4c70348a19df60c4c723486d805e0c4417f82130876387c77681fd082e0f7c57c403d8a9a00bc32b803d079e0f841f48003270634d401f88650fae1f6c435888510da107c6b680e11b3a39040e38e4690db4e0c9a381c7135e3904723403d8cae153401787e70006105c017872327b200f4a198db88fcf195c2a6803f03fa53fa10dc02f0e463bc47118f030cb600fc2aa83e10fce1c2c10d924510f2486c0c482730c25086e2b8857504360c4c72747e787123c0c01787290e4e15ac78b87e70ada15d429f817d1c9d1f9e0178e23007e150a21dc1c908751ea60ff8d5688770e643948311060e1c9421d87a90b0e112433282470c891ea6387802f06220bfc18387230e4a074c450824904261f9c3d48d411dea3c544d283ed0cb2240460d8afc8f531ea401780031c8e3bc40fe82250c9a21b23d4c02f0ca61ea46908d1d1a7a08940fe886d958a)))) (q (q (ReplayFast.packedGroup 6 0xe361c486d486270e24a71430787125372169c3890bdd0afe1c494da856b0e24a32428f8712513a10dc389251d06561c49280821f0e240874187871214fa014c389005100ee19691e6801b0034349402ba4365062002c047074d00061478001043605f400283930aca06540158567005e0c3417f82990b3200ec38b8bbb035201442608df309764aa4244403b80560004147821b02fa00141c985650ace06543f5817d0726158401d82b510f2486c6f581411d3634a40c3838c856b169474d86571cc50016000803b071200ac2a4800104360afc0ca87270e5205f414782b50aca14fc2c98ea71d1e11d400242b5871200ac2a4800104360afc147819502fa06842cc802f0e521c9c17f84bb0e4a0c34260829905a6158429f856d0b26168c242871710ee322c64f8bbb24b613a40db8e8f26fa2ff423a834905690b4e0008e9b005e0c3417f8001053200ac2a4821b057e0a3c0ca82d31d1e06a42b992bf00a221dc92d937d255237aa169c02f061a0bfc00082990056086c15f81950b322eec38b86af05a64cb456742d38e4a06545df8723177a0e640fe85e317721dfc3c08bb7174e13941a1954d28dd0afe39384bb0e4a130437988a52e210a3e000802f1c1e065401580011d160a3c7318e930a620e32147c599005e077212ecedf106108c645983732939086e000802f005616640eb4195800200ac1f58e92807700bc707402b805600ec0ca41f987121e8ca7641958e4e000439481f907121e8c0ca41f98e460e64000872503f216dc3c2816d0f0507e61c4802f0e521c9c3d1853f0b1207520d4c02f1c1e3a8c13c8dc6815b00bc2a38e0b1aba080473b403b8056072c1cc800100760c1c392830d03520b3435787030fd6223c09681f9261a14342ad80bd015a29cc4388c8883f30e6401d800103520c3418382cd0fd65a7a0d4c4c509761c8c39281a903f21e0c33294fc83f306a439487270e461c941c4806f02da05ac3c281310b5616dcaa541a9871201bc3948727035216bc2dd816b2bcd06a639487270e461c941c4806f0b5e17042dd87890a7e05a4aef403b80020e64183830d035200ec0e582ca8353039425d84c10912169c28641958b5e4d7a01dc70328cd00ae0008e9680170174b7d4001805610ec10d819500160e6421d8001005600ec072802f1c6e39bc7058e7b1b1e0a3c2a4823300c608c20cac001087639ca005c43b000239cc000800a828b593c411403b9ce639bc1f58e731c6e39bc39381950076051473581a9243e11cc99587b0835339cc737819500761c9c39282a323961be47414145805e382c71b85750e520c4439383070e4a11242c682471b1e191403186470b4221dc37c886b1d0638749a5403b87120654739802f1c16152471b85750e520c4439384bb060e12cc3928c9f0b4626b40ec887710d6496c01d8e7f028a39ac224858d048e191429f86270cc6159463c8e77082e399a0a2c72700d60e0c84384730d864cac741403b805e382c2a485750b4621dc92d803b08923e7a01dc02f1c1615242ba85a310f2486c01d80810e4a327c6c7806325b60df40a286ef02d629ea0cace73005e382c2a48e370aea1bcc38587050b4639fc741887910ee486c435803b259637046f3821b00860b9c95440e187e22cea015c001087600ac739838901c21c9c39492810a8206549f281c7057a5a420cace6f1b1e0fac0178e0b038e34940188b8705a621f42d295050de60c4c74140e1871200bc7058e6f0e4e1ca494087250c8e1954a8c8e77048a242c2b08d8f1cfe399c0ca83e1007e03846928b8725da1e9a015c001087600acb818e72805710ec000969f005e382c0b98e7b1ce615bc2a48e6f005605f43918393038e16846928879243606a401881891cce15942b08e7f1cee19b42e58c9913521a2a0d4c02f1c16152401f93d9082e39dc2af859d1cfd00ae739800b87d639ba000c00b0002011ca2e802a807b135cb63402b8016000402384c50966039c21c83a68003002c01e843b073200bc0fc825d057e000400190b71c3e388c68e8e1700be4abc0159310800300bc39283af03522c0c0ec83dd10f221dc90d925b10ca0004018887f1a610f761ee8ef11da2195c2b985a087bb196c48c85a50b421bcc35983131dc90ebe7768f031a723b542a783d716cd0afe01e87290e46158430786632d3d097601e802f0e521c8c12e85612612183c3238663057e000c68e8e171aae353c71342bf83f635c46898d831ad1097601782bf075e09747118f031db2196c6c1425d875e151c026802f03fa196470f8e1700be4c420fcc00b08760e6401783e904ba0ebc0fc8e1f03fa3c0a1d7c02f1a3a07f469e41f9873210ec00583e904ba0afc32d847b005e0fbc1d78e230a9200c40fc85971c9e0f7407183ef1c9e00bc71180310a920e6439483110e4a5aec6d29519170e0df46ad87a705a630e45fd921b10fa5414b24818887bb16546f9807f09761304232866c875f0afc1f7865b005e07f40ec82bf005e1c8c0be807f0b2a0e4c2b28e2b075e1bcc37a83131c5d0ebe2d2887b10a6118c2f48c99193a41541ee42bfa7063bc212ec3e9075e00bc12e82bf00063bc469a85490062195c43287d7243621ac43c84331c8e05f41c985651df21bec2cf857108f10afe12e803d07d2196c15f84490cda0fac57e42bf84ba00f41f485170436) (q (ReplayFast.packedGroup 6 0x1efa39fc68703520d441ab8355067634fc41f873f123e23e448d88c911f6245435b91792ca622f239fcd3f03520d5c1a8835306aa0cec39f895b142223a44b9893f06421c8413081e10a2a1efc71e874b139a58ac503473f8d0e20fc1a9835106ae0d5469289ef09ca253c19089330e7e25aa692ca0511ca25bc49c8d2512ad3506474868d11a1349619084ed0e7f0784a4b41a98e7e34946a0816d03523526295853d0e461a9469f8f2e8353009c00b81050a5614f439186a506fa06a46a2c95b093a255a6a0c2e90e7e58542e280009a4b1cfc17f818102f634946a082e506fe1c2414c4d418e7e0bfc39182e3256d34961719614935f0a646cc82968f1f005c013818102f60b94a44473f802e05fc00f8181004a26bc1988315096a008400485d901761cfc3a0962b1a4a35043c7817d02f607626a0c53328020b8c04787a29a4b26bc0bf818106620c5425a80210bb25b7c3a08d218a5614f435449af921a26bc690878f82fe007c0c0878f062934861bd89af1a4a039c0bd8d211f5a3edc690c17b040207fc84d49af9a423504692852b02fa05fc29e818102f60c541bf82e903b20b8c6a4817b1d0a38c479681fd135d35061be87a29a7f27a4698cd31129d34960108d25238d34f606882469a6b427c87181fb1f7934c634689e49a4b3484196816d1a4a280c047849b136134966928d2d89ae34a6ad08e149a4b023c0b6894b0936255a690c17d02f60de40ea4d1d82fe060419796992d0a0c5268cc60b066e5a6268ac17d003e009c0c081332a8a04da689c17d030247d259dc4f11675327e11595b69917208c60dc7c111561bba5fec33d067e248a5fdc769245d2e1e1a0834311e12cee3bf850a8d2305f40c0835b025a1b5c16a45ed8bda1a2e081894e8bdb05b4182894f12fe0c8c0b585ed11da20cca8688f10f821da43cd882327e623522f6c34116ce135c4f443058eea2002116c7751c59078e2e09614812b2b444a78103004e005c5688105205e0984013801715a2041418286f302fa05fc0c0817b0d160c5419d85ed02060c8c6e2900f20262cec5c38b671066529c2518821104622dc28a87c110121d1c3a4814d2ce21af411685cd03ee02542a986911136078a5c3c37712fd2cee19d8b3b16ce0ddc4ca4b678646585a59dc4d109ae28143ba8a128bdb0d5c2f64b0b916a1e84a72468b8a5614f434581a88bdb0d8c3b4816e860b005c0138ad1020a17b44a78027003e051c182813102fa05ec71c8e0d1bd2370c15482791d4a3a8437e8ea88bdb009c182801715a204146f68946860b0c140a3817d003e009c0c085ec95a3005c013818102f65222567c53302fa14f40c082cb05a20d7437349c992ba178c4ac49c58f1647c24d7c91b11f21a3448e4931820623e2313c6e3075517b616596750599175e2f686270e7a12b425c91f105f6175a313c2f7060647c425885d6898f11948f444c58dbe1d5225ec18d03a912ee8ec940487d306bc915419980ea01f445c414b86a60cb40f284c503320c2c25e84c72db60a5c0a589af1261066625d835303ca0cb48e391af138a06641a9832d098a2714106829d03ca42bc2af80e3049b09341f48246833346540cc804b0c4d27160f291ba898b079425d832d06a6131493f96db062926be03c807f048d26a671d8dfd1ac23de2262c35309760124973810689770d4c196837f02da12ec186802f05321ca418887270e461a8c89d8709098a4cb43f78210898b0c34017829701f60a6439487232af2131405680e703b91316343872325c22c6225dc30d005e0a6426284bb0e461c9434f947f0f05269627a83bb0c2d265e6d8815a92cf0cfc495c2511fb922661a1833f185a22645a64919811603a2485c6191ce1241e9fe844f022223de30c92c4914b094492f48a18ab247da3d2c7a50eb1227e36f86d9030d22660b58c2102d2124c60c8899093a30a244cc6ad0ebe364a447c6432ab20eaa442c3430f3f512c3cf94a690ff13c424484af0a1521f618f945890e71b3c34a87e50ea921960f2886490db07949008865848e4714b5a821090870c74a2894a6907303ecb7a475589ee1d52419c343105f0c6440ac4d72c2d200626d93628fcf13cc26d87590f4a1cf23f2c63d0c6e061a3dec581102a3bda3d8d1fd2585026604c804907110e6629682db04ca14bc29183988f53178c42f88b111661fd41b9959526c254323d3c3372c8e10f48f885f5030d1e962c591f10b9e043a3cdc6d11b4d1d462e7858d030d1c762df87108d6313b435846f58f7e22a437746d589ae5b1c36a87f08ddf349c70a86d581421b0e2ec8e288d630d3c8ce88b724621d2405e86191c691a2e186872305fe00bc14b86aa8cc713ec207863708a1143e2b2874087130e242874627871234fa2f7c389202117761c4921c8b930e24b0545a387124d022d0c3892431167e1c48d188b3b0e24aaf4597871258d22b9c3892cb515c61c4965c8adf0e24b20456d8712556a2b3c3892ac9153e1c495628a9b0e247794549871252022a3c3890c4d150e1c489c48a7f0e2474845318712345228bc3892a4d14361c4951681bb0e2406e40c78712031a260c389236511ee1c4927288f30e244e4446587123bba231c38928e510ee1c48ad088670e246d6414b8712052a1f4c3891bc90f761c4890a875f0e24a38439987123a621c9c3891cf1) (ReplayFast.packedGroup 6 0x1bbea8788230f8222ac48683411baa26e437789e8917b236445e868b093e267c047950f10461f04410919d0682053405081510946266c0ae48d9835225fa119c23304524302462c1a3210520fe0d4897f107e025417385ed035205ba45ec319063623e241fc09505ce17b4170883f11f623e496b8914907f20fc347c095117a0b9c2f682e102fa05ec34785c10ee6076407286730bfe231447488d891eb13943a448e982fa05fc19d824716a5236618d836d1baa208c3e087a8918b005c00f8027004a57fc6ea89c28d1f0c6c34794e712ae25bc50295ff12725394130872103c2498a45ec17d003e009c0bd875f283635644de870701ca0762347c31b0352539c5a9868f06da208441187c1293a251c4af89590e96248241fc027012a005c1738105028e17b40d485390a5605ec19c873f107e183c3c494e70d1e445c811909b222209e44e4483f828e06a404a82e706721cfc2f688bd02fa05fc0c0817b0b820764073808f00020c5419d883e917b255c5018833140920fe18d836d10461f0441f949d12b920fe18d836d104622ac3e0852b002e39b439885d90f524d6421b47a9a93a25323a5c72103c2186c98c46ab8a5614f4355473f8e4a0d8c8e3411d86c205f40bf8d4a812b1e8c0d4873f012a023c4bd40958f52025439f874b0f465854299852b02fa05fc04780e701ca171c4d6811d04a2249c1258d13048e18cc4b2835f136a355446c411d82fa05ec85f8fb12ae23f8c0498661023a43923d4c0950e7e1d2c3d196150a6614ac0be817b011e039c07285c70f52249c12890bf2ae23f8c119866121c91ea60be817f0a7a092c6ad863323951d2e3d1808f12011cfe04a81a90e7e127c48d473f8e7e22f43a5816b093e126c500474b82221e8c00f83c901ca039cb0a817d02fe009c0c081330262356c3a582cd0d5e1fac3718b87107e127c3d48a10907f127c474474b8a6614ac1e485c702f60d743a588cd04a255c433390ea8e970cec18d874b04a2251427689968e971d2c24f8a108e970cec3a547a989da563c3e988c12782113a39fc7a301ca039c39f88bd093e05f4168817f02f625cc1aa82510f5224fc08b824706be23a239fc7a301ca039c0be817f03021abc41f8d5b05962b3c371833b06b622f424f8a1111d21cfc49f48bd893e263241fc5330a7a1ba44de817b093e23a44b981170f53416c82981fb1f411d2e8cf958e8e7f0944aa68dc8854b565ca5340958f4658540d4817d02fe05ec2e0873f0e12025434780e5107d0256b0a85c50e7e1c2438185c10f4605f40bf801f004e03943d4874b026222f40b58161012a091c18b88c521c20a9422e899e854b06a40be8987127242cc48a918f03c2208c73090bf054a43a2462c9a7093627f23a5d6150e7e1c0c2e085c50e121e8c07287a91a2a06a40be818102f60b34348874a917b007c013813112ca05ac24d896e8f5306a40be817f030205ec1688355117a258c47d8965118a0a64b528335048e25d449181e10f5123162f6896f08ba438245ec17d05a20d544b8473fac2a17142e087a3035205f40bf817b01ca1cfc875868f107f091c1af874bad4a17b40b7473f81ca039c0d485390a5605f400b817f0e7e2b4434e82f70c1e4d64123868f02f655c486f90e107be240239fc1a90bda05bca7390eb0d1f1a3c47a892504ae24ea347c68f11fe095448b468f84a2094c4c44355a1d2416c15490be83530d540d482f7030205ec1719533052d078e17481e286ab06a41ba81a906aa1cfc1a988cd11921a3c1a888d5004e007c1ab88f1026220fc12988e70a6614f4b0a88c50b821ba4474874b0d6e3fba41fc35506a223541ab817d06ea42fc299961520b6439c15490e90dfe57d239fc73f03520d5c1a98945123e1a3c41f8253141a22f41ba88c58a7214f4b0a80e503f122f61ab8353128a247c1298a0d06a225dc08b8027003e0d5409882f706ea3f5404a874a907f0d5c1a88977022e009c00f8355026220fa39fc68f03520d4c39f88f506a20d4c49189210e420d5400f80270262045c45e87cd2b1d22f61a8835312460984190833b10121fb4734883f86ea416a39fc73f03520d444b5872103520cec486967d129d1cfe27681a9067605f445d87cd0e7e05723a5c027002e0414295817d0a7a05ec01282232026432449886a52c5602ec84281fb1f5d1cfe05e833b0e920ddc6a8468f83520d4c1a8835706aa0cec3a5868f123a284c4ae88ed12ea20fc4a0468f917a06a41a9835106ae0cec38f8a0709ce1a3c4af891f12ee251419281e104c21fb43e692488d1f281c4e681a90d1e0d441a9892306aa007c0138131022e0dd4831468f917a281c27389cd0e7e1bcc0d4835106aa0cec0b8801f004e35343a394a11cae19dc2bb86190c3a252c34781311aba231442b84932d2535760be8d5d21860aa482e4d5d82fa08946abc11720b1354630c8fe7045208947f0494b939a22f439f8959274e126c4a54d4d940e22f40d4835111821f4c6929403128d349694888ba940f06a41aa88e0939b0ddc0d448e583c2498245ec73f0bda06a41a9835106ae0d5419d8915140a23944b78939107e255a3a5c6870e7e1ddc0d482f70e761374265835306a20d5c1aa833b121a27bc45e88d1128e2534055874b2d9522f61908721126625ac4dc81e12bd120fe13087212c9e1f34a01474ba9e6))) (q (ReplayFast.packedGroup 6 0x8ac46e88bb0f9a1f2448a88b5132a3adc08e898891bb135c0bf817b1a4e394405091b91291235604a817b02fa0c7446a83410e6a543c4108823233a1f0411588dd0d76464409f919291bb05fc0c0817b0e460cdc68c969904221764050802111ce0c541b089d291ab539c0bf818102f6235439183371a325a6410888dd0bb2028426a80212d925b1a46ac31d02f605fca7388ed193e2354490c3592cdd247e1b08314923b038c108491b802e007c01380252d8e239c26889c28e6b1cd4a874911863a4a52486d231045252823f7c5390a5605fc0bd82110fde5a6247fc98911ae26542769411294523ee12a89c711cf1354b6348e19a3a06a23fcc2550ff123663009698855305f4861905d22323f9c154892291a312fc21f84848f630eec3d8429185220baa466c47123e20cd435448c99312249430d8994918b3efc2f6482b863a13540a847f989da20ac72b479f8c364b12380c7f929411aee0b88a028d4f0da44a44691830205ec199829686d305c43488d450d2205c44ee8d3f13ca0c744f483690e7e23841a1833d13de25ac24888c513b11a46353894f09a22d9c1a0833d11c225ac249869113b11a9e4ee817182e21c044f486a70f3e05f40c0817b0d7623fc46482f7059a1b8c4f748c982f61aec41c88fb12ee37c448b8969067225c241cc31d067a4fcc41c873e834b0d6c0d2479f93d21e7c48846a793d21e7c48889e90e021a9a3cfc79f0e031c0417385ec8e0327a448889e911920d0c1a087010a56005c013853d030205ec08386a311c20a7c46689ef0eda3562464c31d06da1cfc41186870f82543407d891111d21b54468470182e223242f687050e0227a42778017004e362408388e911a326e46f8890c919b0ccc4f0891712192326299853d11921ba416c891113d123260b88367002e009c37182eb2ad6041c47480948ddf1da412746a7866623fa0b8c17113d21bbc0b588c90eda22f4464831d030205ec46888d9119a0cfc39f86a706d9236618e818102f60d04a87873f0d4f208c34387c12a1a03ecad786a691932324468c4d7063a234445a872d1a820d0494a961712a5234618e87a10f92543ca86810311a123260bf817b11b2349c05091b9119123663e488b51c2a17640bf817b232a232646c834111ce232448bc2572812217a46cc4d7063a0db441188ab11b24a54473945711912446698868b25c123a60c0817b26cd1bbe4f4817109e614cc00b8027030205ec2f68769291a05ac48889170eb2246c9648107053e0ccc47484d7063a2784a2b86ef1191246e0b8876909e652340b589e90bda23a418e8017004e05ec08395b10539245e17b85ed0ed213cca4688e9063a005c013818102f6041cad8829e922305c43b491cf0ed217b400b8027030205ec5688107053e1c047ed43e985b20fa241cc687104620e414e48ff830205ec4d748f182a251d43df48d99222217c4f948c782d604ca35dc343063a135c35d417182e217b417381710f3f17b435fcad10666025235dc73f287a210a0b8c31d02e223644f783430f3e231c50789f509d220cca5387f10e7e20842a588b70e9251bc2e586bf0d763c023cfc9ef068623c43cf89f691e327bc1a1853d0a661b9c18e817d030205ec26b88850e7e210c343868d01f6254c14f82f702d65a0246cc8d913f625dcb398821233a3afc0b588f091b30c740c0817b0686529c4108823116e1f0445588d9289627dc3f8873f2a1a349c8e185d90d0e03ec0508953053e38a419989bf0156244246cc9f51b6e25ca19cc4f3067122f627994be912f0d9c9dd47359042467445b89148d570c7ca87468f8efe36221b4c4cf063e43e442e43398eda362212ec4e7249102561b489e5035225fc04a81a905ce17b40b7825d0d1e243212ec339012a0974295853d05b20b84352425d8352025419c868706d21cd418e86ab05ce283c12e89728e7f54c41b646ab8d560ce239ac98d11fe264417382e1064e135c4a489631ca2040c13095a486d30ce4295853d0de60da435144c3828e1cfa1b4c4c311b20da418e88e1252a2762261c8d906d21c8c3798339012a06a42618d2105b20a2c44b85d90042471c013801f026206a439a836111c225ac499890d022e094482e473591d205f448b44c383520da404a83390de605bc27788d90e4614cc0be801f004e14f439a8763170e22f416c81310dd2122426191c7122f0d9418e836d1042467445b89ef11c22456918957d294122f619c86f31a4120fe3df8e3c86d305ac1b445e78206408a1b4c49d13b90ce645e833902d6277219cc33906d20cd40c0817b2a660a7a1b4c83f012a06a417588d906d222f4a7384d10bce24060698d8a8bcf12442f348c586b605f40c0812d1a75179e4a98911126e0944b2543398a0222f40a3883f012a06a42f382eb06720d6c39f91c70f0e35222f3c8bd29ce236441f809505b22ff418e81a9121a0db426896c710461f042f387f113d1179e268850102f64c3c100909b0f1a3c9c3c34369917a236441f809502fa05c40c0817b1236231c18d816b29ce280449f84d104a2078419f83691042208c3e088ab2326054ca4e80fb020203f4051895b05b20a7c4b98335141e1c7c73693e30a2a179c2ef82010cf2231247cc4dd2cfd23a61a0833d11a922f6470883f13ca23640d4816f117a005c013818102f6041c14f8317066a) (q (ReplayFast.packedGroup 6 0x5c1c9417f802e0e320bec017062505ee00b830682e3005c1694165802e0afa0b0c0170569047600b828e821f005c43340ff802e043a04ac017030d00a600b802880cf019c991402789ba5802012c13f20b5007e09f81431e91005e0b8809502fa05fc0c0817b06d2005c19796990bb20084248801f06ee0df446a81d70cce1e0a00fc017035204740be817b1d0e23841ba80fe802f0da40b8811d012a14e4299817f0a7a06040b7814729ce0a2400b81e3066e2354261835b02c2059432286e90551005e1448369023a025400b8027003e1fbc1998105004a408a00fc11d05120da40b88e8702de051c04a817b029e54cc811801f004b05ec84d852b0a7a1a9446286a6803f05c404a801702fe007c0bd8025232a0ccc8dd85a111d21764050833b0d0e53c448d8990851305c40b78369002e009c35f878d0f0e1a2c2f684c30512041235fc14702e202540bf818103c6535446a468b82e205bc1b4811d012a14ac29e878709860ccc352868b1a7e40822f6c09502fa05ec0eb81d50cce390a1b4c17b0bda05fc04a86bf23760da410848c584f2445a35fc11d02fa005c013817b01ce07540ec82e70e1e041434590228bdb05f40bd81a905d203fa0b8c17b02fe02540b8833704225a6446281e30a6614ac0be80e703b2171c1e485ed0e6605ec0bf809504225a6408e81f3002e009c0c0810704b60a7c345900d1c8a40622f6c80102e305b4295853d0d7e17b4352811d02e226444a48987002e009c082810320411afe0c08095066605eca99829f0d0e05fc8ca86bf05c646ec05085d902e253c44c8498d8d9e3c124c4c34d2345261e4c6868d1291260e7938d4692ff0dbc1158822835305fc0bd935b0351081605582051c7925f62f087f092f71c34817497789a621f24bac4ef0d1d25ce30c944c92e318c49c8496f8222551a4b5c4cf10f9063e0c78e8092d319c42e7867292cb065c2d1496383b601140eb400f80c2024c007495f84d652aa451ce5903fa228a060c0c10fad257634392d087531c541d4871a826f0054008813692b7052415a96da92b313949b849578bc2346a4a9c59d1b4521b61ac81e5048e06e4391833710da0ad40a495c890db0cdc391835903ca5b6c916886c929f0eec05e811127f9253627b86cf0ebe0d843ac494b863a2084411919d0f82464409f8150928f4e647da456d86b215b22b3c2db0acd234625c88d0928b1dfc9d3471d8efe1c724a0c319252924fe0a3941292770f9c6fe48d984a623622ebc7610bad24e633091da926f0cbcad3493386a251f2498c04925510c4618183108f371da43cd492d85fe4cb2493c5f71dcd24960178e0a85e70cf46eb42038642080a0d1c17503450bc617882f28adb55dc2b6456786b2159a2a1c4f50a85248e3908d86923b56ccb5845dd8a7e1772185c30b24f923fe18c94ea91f70d1cb2b459786ba165a476c5572b31006600b8018841300bc10448d986524c4a46bc557285d0a1e0178286902b0cdc8da450d85be465a23dc35d0a190c46188847a88f31d9c23c47e789ee227c3ac47a989ee0cc41ab87a28f4b09b434247a38eca1e94a12478f89ea562235dc76126fd093e1ab876b049d083e3b187e683c70cdc46c414f816e4eba08ec09502fe060408e820f065e5a642ec8021029e23541ba81e28d233544801822321b9078e197817f02f6084407387a2829f05fc0bd832f04220284b4c85d903c6053c68d8940829f0cbcb4c85d902fe05ec10880a11a36053a248c17f03021c941ab8314829f05fc0bd832f0422028405b89d109aa1aec248814f01f60b8c34844918f7e1f048ce886309211aee197878e83c71aec4a0895d064605fc0bd832f042202843f780b713a213540a987bf0f82467443181e3092305fc0bd832f042202dc4e88a0f092205b45014491892227dc0b488ed0696139c282815d02b6115c05e81112b0226c235dc17f02f60cbc10880a12d32176468d420f812a05fc0bd820f2d3246541b4c33706d225fa107c11d012a05fc0bd85d9041e1aec17b833b042202843d488151a3223ec473892c8f5305fc0bd821101421764300860311ce1ea235dc5d9004205fc0c088d50d76205246ac7232c8920563f7831706661a9c46a833f04aa205450448d582e2250449c82311c291aee2ec817f02f6180430181710f521aec4a089391a36385405088b304220dcc19988d68d7718040bf831d067e235435d88e706da028441191bb0f82235ea4e86a691ab0cfc464c5d90fe11ea60bf8171002e007c013802513a2270c68d8e15014222cc1b991bb0f51083e2ec811d012a2354050820f1a362642107c20f0bb200840be817f030205ec3918d190c020c544be89890676038c07387a303b2135447f88d702d6130c4c388c925e2265247fc17f03021c8c18a833b124a14cc295801f004e05540b788c50b8e247447f835d0ec6258c0989502923b23144c6815502fe06043918315124a14e42998223123a265432283652c9a4eb495c92c3130524760aa817d003e009c1ae876312c604c46ab48d58bb202540bf817b04220cdc19989911a5a252208ec8d5012a05f40bf817b023a0cbc46ec91d1cbd04760bd94e711ae248c4c888dd023a1f244be88b5016e58e470a492391ae05fc0c08723066e5a642ec8021062a0d641b08963132a05bc6aa88c5131904760be817b0656) (ReplayFast.packedGroup 6 0xe1c4c0899109a20474479922f0ebe27ac41187c11a4e22ac41887670de6147c28e80070a32144c28d89e31ca20e0442f800c91e723cc4c848fd86ba1b8c469411d870e0472471c6e3283d12ae2ad853e823b04740b74387870a264447e8908870b2644484899109a212ac3e48e5113360e141a7834911c623cc4a8896d025a1b5ca0f43859322126c4d0899111e626441c3838529c21394495499b930226441c3838529c2208ca5349998c6e15222dac5b50ce5265e2fc96e8895726442688387070a1c8427284aa932b1b4c3648094932304744ef498f86825b1a4c3c46b24b1175e31285d6930b0eec204949291a713ec469495b904224be45b8770925722ec3b8492989f205f40b3491b9616599a232c5bf0e321194923490fa9ae3a223b8c3bb0e921d1c30c86af0ee1242624e89e691fb124c4f8824f13b523ce24989da91df597c1fd839d060d23ae33687330ce123a6223848e91bf1b8c46f93de898b18ac26248df887e123a46dc3630dc65032469c7590eba18c43c648cf817a26921c0c45b0701232e27d854e90e70b6c43948198ec61ab208ec11d02da26023eac13f1e7d1cb609f950c823b047439689a0823b127c08e46f58d621bd2116c3410da904764f3811d11d208b208ec11d0fa908b64f8816b023a1f5411688e28fab13644dd422d8faa08b4277850b0eea27aa116c11d0e5a20643ea822d13f212544d947d589da135c3ea484d8cde1a540c04819933212544e0477d881213642ff87792bd6581c238804d2349108e26d8b3a823b04744f1877d1032531c3a1842290331df4396876d09e618c47ed8d7b0a164cd42c894c2902f13545b347d5863e0e141c38721130d1df60b589f10e420d0c47184ed070e0e1426a88190faa1efc09f882a884713bc39689f113ce1db43f094bd12da24d419e842313d650e4495890e88470c7426a84152b7e1fc439f8df12d8e2544343890f0142106c48e8f2488430e9c1d280112d590e061c083850ef9047608e8155082a205a08ec72d0842047426a872d121205ac47788f311b60d0c5b388d31f7e127c475411d823a1cb4210c45902d6236a08ec31d09aa0e041c28909023a0bdc19d836306c223bc46784db0ec609548f8842106dd047648484d507020e1446f820f023a0cdc47e884d084602ac0b588ca91fb0c743d087c91c7a4fcc47e490987020e1448d411d823a05ac465890384ae468471e48df82d623ba423c31d2712394240bc817108e26ea210c8230bb21082423c84713d613b476289f0908f211c76289ea908f211c39089f0908f135418e8387070a261a40bc72d108e135c396895b0682515c1c38385102e21f4276825511be240c4ea892f28d62422481c381070a11646e648df925226dca358902908f0e041c288db11be116448d472d8e5a05ac471477d863e134c3be481fa812470a3bec5e1103e3ada3a9c3bb2d7247ac9fe846b08da1994b4183070742031a396c72d1d8a27c439688470eea1df43a9898f12f2125c4c24753908e1cb43ba875312f2254c4e788851381254e3588821294d211e400872c8843211c21047538e5a136c9b1872d0efa25e43a984ed0e420e1c1c28985294e1354a5a475389da0d3c390811909aa1f52396c7530e5a27ac4ed871f09d604644f884d7092e1f544f383470f3625b2396c7530e5a04644ed472d89da0d3c39689eb0e3e254c3ea47538e5a27ac38f84ef0a1612bc26583bb2d7204443a9834f09da1f523a9c72d13e213bc28583bb117212bc96184b1293218dc3a980e50a9249dc2ad84028fab0e1c1c284ab0faa056a4bcc4ed12ef0d3c483c90710e302f40ae88710fa61abc460951107761dc69ab94988e5b27ac3b8872d09da27c2396c7710e59258618f88058682265a396c71f070e0e1426b832b103220143df882111521f34a868e510e5a492434389612a1e26024b0c0fb027e563c4b08f2112f11dc63b689770ee1261e40c961092ef0d044f186d50fe2256e2f089ba8ee31dc44c0495389964d8a4a4c6cf2585251e2f08e14923717846e649078776241a474c4f30ed2142a470c32d250923162c3844e8097079417c826b0426471402580288e6b06bc39a489fa33a22dc486487384ca3eca436c32f2c1d219e728945b23511fbe18c81032a2a05323f3c32b1ae51f962f980948f5301e485347a789b61d023d1d63b128d1d46b458cd28d7f16bc0c5919511ae34bc0f4869701291a9e1ac82dd29751a96282868b89ca139c54c45eda712054a2a7c357066213742a745dd86c2475a2e4c16b14fd167e068824a8b3b1da4a9645978bc225da2b9c4f1271515c60818bb48adf161438185c6802f005c4364567802e256a2a7c0170f45153600b87a88a93005c3f34547802e254a04cc0170131131e00b84c68a87005c3a8453f802e1f9229ec017113d14e600b87a68a67005c439420f802e083a1ccc017073114c600b95fc8713005c1c4452b802e57b228bc0170bb9130e00b85c88923005c2cf447b802e167223cc0170b2d119600b857288c7005c2b8443b802e15ba219c0170acd0ebe00b854e8727005c2a6438d802e15221b4c0170a8d0c4e00b8542860f005c29f42d3802e14c215fc0170a2d0ad600b847a81bb005c06e40c7802e031a154c01708f10a3e00b84648513005c23141e3802e10ea0d4c0170865061e00b83ae8303)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x382e6288ff118ad381e19a86a10e71380e2fc8994914b0c6c4524d6f8f4235ba700c3bb1ae51b4e6a086d30f6137f66a99501263a17e418390b49bef058410b40d78776034c06b94ef1a2537b624e8b0c9bd7126c6384de99666178459c4de7aa021a7c04a41ef882607ba6f2c4f528153776310920b0c5a113a2a1d2b10a852e1e2df8b87276d375e34a869b0625012e0f2804a9ba3364c33941bf8c4206fcb5c481b9156206a6e7c04500865b14a1f4dcd865644a20acc0bd022205626e3c0470759206ea24881a837f18840df44bd8dae12f26d9c4f527be555c29f4d4187764ea46a04a0f812a27745074d41877613d49b28d8123fa35026d8c5bd1b651b963128db08d231a447f343b98af20ee497e893c856f1b7437282b68dd31ba42454dc38b6e02526e0c5cf0b0619843224db98abe0a7a6d9c3ff113a0762496c92d065e3c4c1bf4db186ae15226d6c49d195136ae0f4928893330d5c4cc4da9a4922d3a6d2d4d90e71012e0dc804b2d1a0c526d0d24918011a2e03a9208809709b40dd804a850f0a1c10842b7856e1a2a6cec6e3126536563928e008b734e940928929082216e26c9c5572b85363e209809e9b0f13dc9ef4d8588d610a26c1c52723a11ba623586e8897b1b8c3c14013802612f49674d7989ea4f7c37189fd0a7d1e9623587a4897b12f449448df8c4235e225ec8950979123e27a8d81089e11348fe848f11be1b946a04d81877622e26bec3fd1af7100c02685bd0759257e093895e9af34f145684d7389ea113c2269357081e35ca3d2c6dd0f492b460ed8ad103a935d60ec9125241535ce2c5928c9ae30f9c7224d6d891611ac94b4d698e4e17dc4964d65a7ae3dda4f4c9e920c535766ae92a29ac30d4c0f2832f23ca158c2f5860c9abb195c8b8865122ed195e326865722e51f7e0a487de9aaf457c10a4d518ba23a226a6c18b24de46ea6a5c4f50b7e0eec33886732cbe18b40c34d49a41a3a7a6a2c30323753506a7486448ac7085c2b182109a7f27242fb4d3ba5ee19142fb8a0e9a63133c2668b748d174c6c04a432596fa1a2c5c08b6d064a2cf2697c2612b9934861f883e51ef50e86316830713ee0e842b24d1d893a31ba68cc7b71ab21b6429f4d1588b63fc2689c3fb008e100a687c6710cde16a40c34cb184ca1b5c1ac82db2aba4fd25fec69f0b661c6a5ebd2cf249d2e1e70d80d6923b0ccc76345918b2216142014565874a159448e4b49877647aa59fc53d0ea92cee24e8cc294c30d0c19e8a60961718f429f85f71fa52c1e3b3922e95a315742e349278ebe48ba335c601087a145e8ef86950a2e0c1c2d4866a91df126c61e475389ea0eec2df88ef1309035e1dd84f50ea605f406b96a6861f0c3c92940b98bee02e42248437124e0e8c04a4acf8292553a509c4090896367c29f4a1188060ff42ad83ac941f07a410b491f8e4a079448f44ab8776526493b84ab080528362738d0e91bf13dc46f4a0b825e049c0144a09831646522fbc6090bee0252503c3c10b620fea382c6fd0e0a0a6a142c02f050916e6095817d0436027a2d6c5ad0b720252502c49b1911280e83181411eed280683c81411f2908660f482188d0b11ac34249fd88d64b0a4fdc601238927e624e8ce091ab09ac46a49f7830e145c2d996ae93eb079410849f38c6648e24f8d49d17ad27beb629445053927ae0c591bb042a1ccc937410b803a004408542d386ae0b4a4f4c13d205d279e24e8a9e93cb476466349e382064f424f0d1bf2d35211e16c86ea8eaf135442346cd8ee618048ef843d10990da6204925306d1078e21e81e28bdb0c742f645398ebe10f429c964707261b343ab49df81ee547a340c68101ee0e3a4eec6070bea02524edccf119da30624ecc527213927565e4868d199526ee19f89ba911b217c960888c90b31dbca5e47998f32216240dc7c123311e5e3cb881a93a717842f18b0693a3152c4e7c6931136215a4e6c35f028e079419990af23a602524e4c7272459146e1a183411545003e28d923e800f001c00741a3800e068a40dc0071035216600388588a43001c2904857800e215a3c8c0070f211e6600387988f27001c3c949c79c52517490b49c3865e0e1a4e0c103179126fe34b869f060d26ee19e8b4893733a3488782d9112926de5908df1196126d630c936e93670b8c7464325864a44a205fc767017d26c61328dbe935f39445d049ad82221abca0f8b3e934f507cb6089329343217c8d596e08097061c025499f8d9a54b24cdc7cd0f9e1fb44089658841f0cdc10742058bd20812169c4fb05a5264eb2a924893231d7c21e82d38eb21b1c16949818666062c13289ae92db0d0c12a8ee292a3208c6e9494390463c3a49ac2e5029524262df90a6817f3f6c31886c71a46061c28b85b30cd1018603080bf02a71f0445581528f5f20841b64153800e0cac26b950d02a63adc07580350f5d23ce13288919b7e144a28fc78127ce16fc339920d0ce2162c0c3451d89ae1efc454930f1c29146e00e838e8a3349946ef45138f9a22ec6e4958f0d5e0444a0f43878f0257521c2c31f04aa2242003c007121226421c0c0a12d8d047619e8b66800f0e144f8811d070e264400388f30d9e48bc782875f0ece144c4c089e31ba60e0449a95871375144e505838713260c743218d6f128500363df88611152349c9ff8504800f) (ReplayFast.packedGroup 6 0x4a1c2c49d16fe2c5c5958cd8802714040b78385002610445628dea8773017c1dc46bf85ce1afa4a5c4d112950e1620a83848a874bdc2a146e58ede1b9232bc6590cad26664cc948e85270c8c697428585260a120f1c75f03c5264627d899093f71dfca9a48e186a223824cbc34114c1250e19b89fa91a31dec4cb48a18dfe22821f4c35907d10e661ac83988e7f0c7439f45338ebe14ca335c3370c021d02208c411070a16b624e849b18f1004e0098385082231c422e8ca689631274544441188224e721d0c33f068228ca1c2c01316e216b41c28c77074212c422b8a73168a321a258d4c714090e86468838516e2004c2d68c77298e2dcc26684570ee612c468e43858b5a2dc400988d1197a4fe433589430686115c26683a1070a2aec91e8b68870b321c1c28afa87430e8468e494388ae32840698d8b12863002335d3f9099a115c3b9866b0962344c1a18d1d96ce2ed2689c45716d6259c5814cbd8b5a004c63bc45b08ae320a2d6cb710026234463b85ad197a0eec04793b69a170eec2df83fb1a260eb42b087730ce532f65b9845b186602f454984e702ba1f4c460877119b931de5628c770d9e034c3d84c7781a630ce9b28d410b161ec25c3c33f068228f25b9c33f06860d045204b718a0205bc208945291330cf444c4411877613d4069844d27fa10440be808d07fa013407449439b7a250a5a7c7610bae0cd455c8165095e1ce42fc817b0a7a49625a2cdbd129322ec3e68dc92942563c91886af0c32044405e890e91a323444a4849b1865252600988d108ae30d2468c50111a205ba2d6c4f50776597c36789491cfa4d5c3d8846d293201d431b85ad1a2625ae065802891a348440098ac511a225ac9174ac5877616fc9db8b8707f6371c2b08672957b040cb7244b1aa02354c98e85f902f612c4183952a95730cd40b2873a93ef044405e848e91a330fc27c845708b630e406983bb1a824d94226858b11a125ae0698e00924f58f4924469b8d361a541838dd68a671a6c29948398bc2599a369ce3d15ed123e1dd93a9091d15ae0758006870b0cfc70f42298bc225aa0cbc18b0455004e009939c81af1d34a89853c80271b4c0698d8b01ae004c698819704522d1c7878829109614142728b82845338ac5ce419781a6362c1138b81032e08a419e8b451be22ae2114c229157a26845b842299be225f4562419781a62e0411383631b16383c2dc8229245e26340cb833d168d065e1148d3116da25f40cb422984520cf424e8b4e845312745c98d0b16e5035e36980d7070a15ac0698d8b063e133c1148b1b12ce32b232fcb371be2330a2b5c839070b035c06986d30026134418e82270cbe15ac917898d0c320e1424d8e0115fa37c463b4385867e515c1c2849b1c022be22b5c33f093a347441188ab0ad6385c65e465f863a0cfc24e822701a6197c917836d10461f0424d8e0118f638f4580465f9982259c59a456b93563adc6f640d78da6034c6c580130a0213442b589f7063e12746fe82290cbe281406b8d4a8cbf0c7c0698d8b0f0e30bc32f89269bfb13446fe84e50a0a21a43d08e1a9bfb337419f825512d617846564d0b8bc239b24fbc56b1073004c36984d101a6362c671831d0451159624e8d0a8743034ca8083a1089e4d941e185648743540431683a1060e27dc0c385b3074e035c339465f993e0704899456b8026134436980d31b160d8c70785b90cbe12746fe922f131a1864a63856b070a126c7008c708ad70cfc0cbc63d0c6e531c5b38c0f179a54046f38197107239b429f870f0bb241f42b54dfd8a02089c3c687b70c3233641c28ca88cbf034c1b18e0f0b72365ca63898d0c3218dc31e833f16ce336c18e833f04aa0dbc9bd882701f61e745e8865f0666379c0cb829f0bb23a526cbc49d19bd1b4e3698b5698932bdc6f88c4a96ef312462b84e50a0a218c3e08e13187d249e7fe90d704464412369c6d301a6004c6248c57069a39c430c93652dad15962b289f68da74844069922f298e3804b6b42279a8e18c406b8d968027249c00982271c4e37f43694b5384ce02cc08346d381a6362c5a98b771baa1b4c3358aca9c4f249c0098227173637f627284d11c4d2e6e24e8b9a924f004c113892701a6362c19f84d1063a2d9c7178773045237f45e94e2f89a21b4c715c4e51c4f49042824e238f42529a369c49b0da63222493c0d31b16004c11384d1063a12746708229ad42490c30c82250452113c3108fde8027004c4934e0b867a3752493c927188b12745bf4013844e249c0098c449a3b0cfc1b64c45893a32a44b38b168027034c6c589bd06c6520c4938e0f0b72311407d8e2305d6004a622c33f063a464c9bd849d0f820954adb8c28844f2d5c1138e271a3a3114705877302124114706c1031751382e0698d8b05d644cc24d849d01ae30ea68ec0d3044e389c9088c450ee637f2622c4d11c1a311471e8b2b0f8231b4431969c844f389c0698d8b1c56089c68e866b8ee619aa68ec4d11c15089e17584d11fd6438411382291ce23472715ce2724224f4cb4b8e0a988b312c7f88c449c4f249c9084e239c1e0d8c06985b9032e388a009c08b0025388e19b8211042a0c24303829f0e66346270fc2510bd225aa70ec3331035386e19f925c9c2f5c3c7ee8b2e9c2738f45764e0f86c602cc05780e3125138365798ff115ed)) (q (ReplayFast.packedGroup 6 0x249e4308863233a1f049248e5115b234bc566465f8026249c32f849d28d637c44fb84e7144d197e4938013093a26d432f84e513ef37c41959129165d26d639580d51ac2028468d85e1155a5714683497789ee2162497c0d52bb5249e24e8926925b0b5c0a549278026234406a863526ca37c424d8afe91a30d4c0f294c8914f17a468446df89ee0d5c3ac86df0db2229c372817b11a215362ac867281af13dc1ab87590dbe1b642a684b5114e035c4ee81e91259242e2738c15124e2f4a398c08b03b116b627b8d151b351046580959b17fd09b649787be82b31b5c136401382b22db4208801302b216b4352c24f195916b60ac8dac88231344009816902b22a042088159194e4bec7f888c108ba1f4c5638c708823004ca8e8159195a16b42088159093632ac6858c708b5b004c0ac8169125616b2208c01302b236b43c0872b02d2104424d8a71136a2982208c9490f8222ac24d87811c2a10442ec950105ca19bc5fe830688233854a4e85d9248e2eca136c2df27cd0566485815908b6115c208801304da1a945b28b9507761cc40b488a91476115452046a58822242c136815908b6004c35289771a12093c506497782d2116c22b873111524674516824f19362b1c55846a58d4a09b648581f302b2115c208801312ee09b4a8e8b6b17361e04530426d92ee004c48581f302b2115c208816904da1e045308b69285a2802136c16903e628f44a488ab093a09b24bbc013121607cc0ac8457082225dca8e89f70f0229846f88ca093ef37c44fb4ac789ce0d2c6c0815c92ef004c48581f302b2115c208834d02d225dc3c08a0114c229f4ade894894c30eec2df924712d250ea500c4e50e6222a445588b712921dc4539497782d20d344bb84e50e6222a445588b712921dc464b490b82b2116c4858a0116f929065cb824f093a2e4a500c90b02b2115c0098a012a3a2b2c5b58b9b0f02352a500c0131216056422b841102d229043c08a6114022b246a58b6894c328546a58a309403004c2088159121629040b4834f140129060b48a3d168a12745cc490b82b2116c22b84110026242c520824f14c2326c684816918662ac405e84e7069605746de87cc94c3242c352c15908b610440098cdb02d20d34272845b08ae2d143528a789483242c0ac8a2d88b6127466c4a0d893a3412485c15908ae1044009890b049e1e040b48a0d145a32846a58b38945b093c58d8781049e115c4e18d4b14fe36f43e68d30941b004c208815908ae242c0b48a0d16321e044e18d4b17fe29f408b8949258a1f0430c949d1a1e54045de4a0d869a004c208815912162806272801302b2115c5a289b50d4a286a4dac7811a9629ca485c457121626d44fbd51d0ac926d60b489779256127464e492b89ca25da485c90b2a3a27e2485c169069a13945a28c970d4b36f4495448b893a2c5a192c849084909b65cc8731158d05661368159002605a451a426d80260c94127815904da32f42088169099a1a944308863116e22ac53084e5069a1dc2192c1591b42004a0acc15912161334273850510c622ac430919d04da10441929249169a251c5a843258026093c0aa841106a20b7c4da832502aa122a4dac35102aa0be419790491801122e1329049173a206c600415992161334273850510c246741368cbd140213344da86e30fc20eec7008159091526d626684e70a0a21848ce8b9b246227dcac7490b941a32f2136ccbd0822004c136890b136a28b41278a40945b09b40b48a3c936b09b426684e50a0a218c4558169147e28f439885bf0f02354c33889b51459242e0098411197a09b42668da9049e1e044858169153136a60098411197a09b46d0c16925e5345668a86e484db1334273850510c2218c45b88ab141a09b41278781248e4e9c2ec8619294238545ce426d941a09b4a8e8b9a84db283426684e70a0a218445b919d2b1e372408886af091609b4500c4e7093a36a2136c861116e4674ac781112942186443187c11c7a09b433883f7140109b61a888b71b921abc8ce958f02220dec1be85c304da489c5634a0d899a139c2828861233a0d2c5068d81929e056a65eccbd18ed354e0b489c314293506172881a9a5f0d4416f95d505f2412265ec01328a6093c2668cbd099a34bc5024d3189ce126c6d04d2f9fe225ba65ec24f0f0232f46978169093629fa697c781069a39c430c9468997b28142738cbd0a092ade55b8a512c362ac268ec5fd1fa534562fe8d138b6e19ca65ec861113e4412520c1691481325e24e849b14f509b616782d1061209ac13681b7036a061c6fb49e993d23dda530cab7128e2ac2119c07b0261089653082331fca08947ef4a338bc217945144411802628cc208877b0b820ba433989691c061c62208c41128a531e62d586709467104451984cd12de281468a8c7789362d8a4b7c49b1905086e22b845b093a325a0cdc16113ba085c10a81e90436066c04a4503a5624c32208c4111a1610441dd8a33186603942e28402882328cc4b784110a0627e44bbc97725e525be1dd8a33099a104435289f925e61154430490b869a242caaa4455916e467427a84552b1e372425f896e947b127451e4c01972e290456584e70a312dc60b2925894c3440486a82231ff528ce009824f28a6004c4ccc7650a9a36041dd899909ee1d94453944327ca03946d8441182d2) (q (ReplayFast.packedGroup 6 0x7940b08247034246eca6287b08e77223c18e86a500260d7c068886901ae13941a1873b194e2c146f5895b2dc1223e22e80d7187d21a600986bd13e6035c22e86a5195a134461f831d068613941af80d126e25b1c30c80a129be03a4494808d1bd51f9e2ec94c08f63312c60488ff178d1cee900861926e11a9622e939c89631ddc98e445d82d2035c35e86a501ae2a0400980d706a61af406a84b10f621cec22e894911561f9c30c920108222be49f0885f19551f9e9628111022e56045f9473b8f62134427283530a0a35ac4308863233a22ac924873b10be4f8460347b1ac260b7c36b95c71152126c3d88cab2b8a217c57c44b18962035c65346bd81ae36b2258c01309621a6e3c0890a8963035c258801312ee2cea258c0130d3612c431a93db2af619c417d81c92b4d12c635e869b0026035c3f384b08d7b24bc009469b82d21dec00980d7111e12c62688353096223bc434869b04e6252c35e8cc11aaa301a35ec49d0652272c60282a7022e22a49638e152d9a1b0435e854b0bbe273a4a5cb0d1aaa2b7234dc4d10d3523be24e95c51981223e3bd888f065a099416b849d19822244544488f8962134434d88698f82252234dc49d0d351cee50e924915b91a6e7288bc484db095c7ee40d784da035c00980d1111d167e096926a893306440ee426d81ae004c0688d8b093209b42cf869b08b622646ea8b148d37004c06b826d0b3e03446c5873b099a38aa192d537024a04ac0b0869a84db126406b801302d203446c58869064a115c22d8bf118da2bcc61c834909ca09b471e43258026035c24c886902d213344778c6d15ee1b4c2f2851901560c943e248ef8026035c24c8869099a139428288630f8238f4266816901a2362c272850510c61f0456d936f0c32104424d8aea90d30d7c0689537025604940b481e52402058430c91bb10d2115c22d80e9011e30e2434cd8b099a252c4cc88ee8b3f0d7c068859e8d370cdc108818d0b71167ea9b812502560584074808b0b7112662cf84570d36004c06b8499282a21a45628c8890d30d0c6ea80d7158a2bea2cfc69b0026035c0688d8b06be54dca0a859f0e772c6c7058c148b3f044426684e506865a84282861910c221a42cf880d0f42068439d929f15bd1cee1a182ab05de580a34dc4990d36115c06b8169158a30d234dc01301ae05a424c941516ee315c3b9816901a2362c26684e50a0a218c3e08adb26de186490282fb0d3642d439d4999811e03a24a5c4e526de14148f68b9e8933035c009835f01a254dc09581251b1626644fb8499141a115c4a58a172642322250bc3431ba928362668a0d142e127461780ab144f0cf4b634a17863613342728eda941b38ac24e8b368933004c06b8169093127de0b089429333035c00981690a021e1ca0a93db0c6a07b4338866f0b6e18524a5c49d26422bfa24cc63508221262317c2e32b4d06ce31781b28bd328942f48aae924f0df4ae3490f86b24a12485c63528d1234617081af011e5792025c02f0095035e06b939c8d9b0c744a5950e8cbf190c208c0d526c905667288e3d15ad035e06b824f0cbe004c0ac8411153210442b2c4e506a613342b287772c26480c48588630d9a1f04468490b9bbe2a4a366c4cd10c61f047288a4d142e290a2b2caaf124e377c49a88632522293a208c24f0822139c1a984cd0aca1ddcb099203121515962668d090a32377c59c8863126a1f047288be688230d4c9f084e706a610448ce962524920c240f28a0d0ac9104627384cd0f7e21847288e3d1bbe2f9449a8b3082b3035c32f801302b20d4c9f08a9682b3035c32f80130822139c6ec824f099a0564366961313ee1efc8ce924918290566273824f17ce52743df919d249230c424d81591941104606b80130cbe0d4c9f08781121e0bec0f2838709362984208490f86a653223f3c3312b4e086e06a86350496072433840d78cbe004c3f380d7121e086c24e95911569243e272890f133212742668aad14ba285e22d936f0c3250d2487c4e5121e266624e8998940318649d54999955a14645134927955e1464514490f9256086e24e8ab281af1f9c32f8013121e035c10d849d140238f4245456595ce1464615421b89ce086ca21849d166e1464683421b89ce127459a85191a09035e00989270aca12742668a011ca2035c08b838b08b6086c4cc8d0681af30bc5d2876501ad280627387bf0f82467443192491bbe30a22b2c01328d61592493c9271257035400b49278c4e1592487c4e706a61334487886110c6467445b96250f824924ac78dc903ca394471e81110d5e2b4ca0f8ade921f139c26685051256086a3f3c7e725e523467288e3d142d1f9e00989770fce5acc06a863526c91f9e00988d106a61f9c8ce88b72c4a48c4ac789151b9202f4088823f0d5e243a3f3c7bf1c7a126c24e892b15fd197e493865f0026093c3958df1140228b45158a2509ca116c51987e6945b2804127872b126a28b42728ab704622942516ca01065644a45494a01865637c4127835309ce44a45008b33001a5894153830915ca283616f9048801b0cac266800c94030cac2739129049e571466e49f79ca238f456c49b5822e0d1c55e49278cbe249c00948f791ee4e9a493cdf111a2287c6f887811bb2093c26684e7124e14146de87cd249226d44a48ae8936b0d4c1c382fb2991) (ReplayFast.packedGroup 6 0x17e40bf87130d2a0f74aeb445b8b821c6a219c7d31182559a1c2c2d929e908a651d8257142900361148861001a10cc00983850ebe1ab493a8493137637545884385801a08a443084330026124c266886929061cb471e80ab0f8a21249d0845b070a1462114c6bd10c20034219801309260c741b384cd0a021e4c9fc87b1045221cc6c6883910464fcc2b28df1183920e63e088ab1c7a20e45914229867e259c12a822916451af643080130d791e4e36687931be22882430c00d0866004c430849306ce14048e4899106c605ba434c49d0d9a2a7a3a4c33704ca4c6c3a448618026588c249801308660034430946b16f213344348823115620e46644869867e5832430c3670a02260c0b7484b86663b2a414c33f29c91e4e3668aa08e8f3c8c4de445d85ae4ec2212d07906fa4182006c45d0866004c006874709260d8c2668aef1c7a02ac3e287c11092218c93384248e8f4e74006c169092600320acc76b240500360ac845d086600343b280132a3a21a41728cc908b644ca006c4330026547400684fb2bc2279c3d884e70a321cb624e8b208d3703540d794cc84635bc466d415988ba10cc009815902d2124c11884cd0e5a2bbc3e287c1015621244319483084b316c22d8ddf070b179421241598a0205640b7423189262bbc6f88c5e82b3117421980132a3a124c0ac876509f61ab41c295e119921a6c2738a21165628da0acc4cd04621ec42738ddf10c61f04455894702b1117622e87471052124c0b4843306ae004c280951d001a1d9490189e4801b0034547474788ba10cc0098747092613345d58bed0e5a460c3df87c9233a22d412e8a6706c626449fc884b18bd1a6e266879310c2218c8ce87c1135e492434d474788ba004c21984930e8e14041ab899113c91d1ea8e800d02d208c654e8a4904621d1a006c4e70019117622e8829802658ba3a4c26506ba0b6472681650dc206dc915445d89261d2416b843300261ed488a816908ba20a427389e688bb004c431849d08b9223e07189bc8e9310cc0098749092613fc266816917561cb43e488b523064aeca468c5f0ece212eb0d8c5a8e93124c3a4882909c2139c53395e113cd20a66ef88290f6a02fc62d47b5865e1ed2414d1832a3a4e823a4c4cd10c61f04396832f0e921ed63b595d48e9312744f8472d9ca22eaa0d9c2d90366577400c847a886710cc009873a8d4b0ccc0f29379127d10ce249843288af0c2417d829a88671d2422b801308661a9441187c11c7a2c42352d6d50acb59cc57044338d4a115c00984e50866529c41188290f82212c6ef8e3d163d10ce1a18433294e208c3e08dd523265b4407d85648867099427284cd063a12743da887306b2529c9b88821104620a430c88b710965aa428286af0e5a0b6c06a94c928ee113c0f6890908661c5a439cac11be22e223dac4e5099a1ed441188290f82212c2828e3d1b7a2c8a3dac8a516211d263a486a508ae004c24988730f6a529a439d3d323911d2622b80130e92124c27284cd294e208c414884b0a0a377c6de8cee8fcf079449047b589ca20a442587939bbe33223a4c4570026124c266834309ca529c4108823116e22ac3a4861909364764b118c7f063e1f9c397472d9b7a33ca352c4570026124c266834316ce2f222b2c69d10e5147e0dd947a89c71e4c3da445788ae004c28f872d002605a424984e3154633c46ef886110c646744559249128e307c67b96130d49147e22b80130a02147c0b7849309ca133462d845b1bbe3fc428c886316b22bbc455835f01a2251c9008c5f0c32005c9b78bec8a3f124c0b484e5099a147c24e8cc908b6377c7f8851910c2218c8ce88ab16f2251c2b28d6b24922b8228fc16909ca13344478cc91bbe1464431851f14421f04496869a8a3f21844318927227e1f04697851e911f13942668cc908b6377c7f8886110c628dc8ce87c1246e563c72889ac801b1334447811724920e2c8ce845b001a33ba2b2c565153d223e60e8dcd18311ec66778df1163d1d1e4a38aa08d37394452444578026115c434869b2c5d147e71e96d088af124c009886908ae05a4626445789c6147c22b873b8926333a396c49318c1115e249872d151e1dcc266873b0a0a302c22b811711ee31fa39dc86110c646743e094031ca238f45d093d315c11cb6280816f06620e1a28fc4e30a3e1cb424984e3183e33dc3d88aa28e5b124c63089c30e75147e24987470a3e299c62f8bed29e6003228fc4cd0f02126c39685050a3e2a8452c8a3714ea00341a28973274d147e3c0888f0f8236f428f8e3d1645223e45d87cd2942492430c93a717ed147e26687c11b7a39445ec8c8d05ca147a396c8630f82394471e888f10c61f04430919d2492563c3968c1c911f28841978aa11a8229223a3c4cd0a02223c282816f06a21e0416f89c3240623bc45d890b0d5e37243a3834d146d242e2e0871891df1f046de8158911f218443187c11ca238f44478c5f15de2eac16d8e1c911f1e044e18d2f144121a600991d88f6349248ce800c8e7733dc6f88b248d7b127424989b719e51a9624e8cf488bb1f044f88c5d19e60b5c70e40d786860d04546401380261a9444788690d7a035c22e873b0f62253465647b181a2362c3d888ef12160cf4a628c0892171344a628cc528ae2c3a477d4c5197d1ec61af80d12a6e04ac09281111b16)))) (q (q (ReplayFast.packedGroup 6 0x593412981e10c36305c252898884f7500c3e988c11aaa528c5c6414d803205bc15f827b0b3e335c1c696272ca20c843aa8c2328060a8408187cd0f82053451d4755ac9a355460b80d5134a50121c6ccd706a6589c190838d11f60a9c41f8cb6871b300c6118e3d2c9a1efc60b919d08aa0eec24f89f684f700640b782bf0e4609ec3e384dd0b3e1d544db825307191f1e13d80190f8e05ba4dbcb4b168223ec5c647c782421ddc308c6111aaa1d764e58c0284f70afc3ae816e803305bc13d89b704ca0b5c6dd80d512421f1c0f681650032493c79049b782de0afc4de8a2b06a24f843aa89b7146d1d569f4964d23361d5251bc4dd0e460e362768b7b198e10240f0861b09ea0e344c44a2b82de09ec4de8513141b1f044e2ce3d194926f615f8cd684f705bc15f827b2bc6335a13dc16f04f6167e3bb812084f726f426e816f057e1d742cf810912be102413d49bd82de04841be89c5021226f24e2cbc316562d024dec103202e26de1298b7a8b3f0d3c39083510b3e094c0f0861b29464b1445d88bf022204643fd8bd5046e593c09081a104be0df4165475d8e462e445958cbb0242102426e87771a02125c67584f5159e09ee13d80cb019e14c40148435073e50122cfcb852c9a2e320a6c1fb02990e3605e838c857f2c4c0fb82bf0eca13dc2a786ad0b3d18464de8cb68b3f32945958b7a857f07dc46581f70eba167c1ab876524060d5c3b2833509f6523c15f87590c6e1ce485286108ebb167c0fb82d7222907de0fb8c4e8b3f47040b7436b867a0c6c50641f799a22c4c18e859f06ce1c8c934814714560dac068875d194a13740fb89c50c0a26dc27c8a2188124f1c264846b075d07deaff82572dc2208c60681f717951d76934836b0b3e561c652436b945649a418e859f146e0dac26e83670eba27143a5c0d309fa28f21b5c25718062dbc65d874b10420daa3aed0b304ae1d7441187c11442137452180a101a62902521c14d2d96040c2518be312da2d02520c4fd273628f69a485430c2d28de51b84dd145649a43918a3d01a610e251ec3630e8d28ee61181f717bd28de2cf8ca4945749a42cf8ca509ba28ac516c0d11b1613f46d1840908a204a409186170a6248fc06c9215073e151a515d2690b3e329426e8a2b06b6034c27e93a50812114409481230c2e14c42a1939a945749a495d89011453331c24b8cd283ef040c13081f694432f0c6018a0d820659a41308a0c942b03549e386192942335a506c1f71045271619a96dd13890dae1b5925f06862e424f9c4090719277e264847d0c2d26de1af84dd0e461d1e27e87468ebb57fcb7047559a02505c5c64747828e102406993a50992277c8fe466389da57e2252c0bd081213d41c6cacf04f713d49e386170a860f143a34203866a13dc26e8723081210e456780cb019e14c4014939b086a367c02885f300a60e3429e87550eba1cccae741f790121f040a8814d04f609fc252820103ee080a21cc4f709ba1c8c20493490c2e2b3c33183c50a6210e46cf853f0a7a11ac76b8d94929b13ec44bc0d52b091d1e298939a8b3f2834593831b1c7a1f04411859f27e630822cfca0d0e8e2c9c44b8e3d0f82208c4528b8b11a2167c647849519c9225e5938e3d0f82208c3df919d06ce2a941a08d7719ca225c67e89f32806563c610811124d5225e4a688a5171512a641084a928611d1e44b8a0d18420cf43a3490f9472243c5254897912e0d9c5068b2719f22a944db80d11b1658fa506c903162527de5fc940319291e4e1a08dd48e8f375459346e189da4dc2126c30904d20932262c761098a2d3a09cc5d70ec21e4c09c86e10e8d17b6067802881d713542f640a9863a0d0c39094a71046376c276831d09aa0d0ca5396c7100a210c41080a901d64674003815c93e727cc4fb89b7164d27de18e896d09da2cac51149f3936e2b0a0f1c75f03c514e60f4939283c70d8429c84ad29661d6431c81e28bbb07941b08337002e038c0668887238a158c4e489dd072606ec2ee49f18952056a1c6c637071a14fc4c3c53d130d279e0f3947893972b8c5958b4a937b2cac5c649bb81562bc20bbc17702f214524dbc9b716b6240c5c549b79656259c63149b18656484a274c32b09d2201a4d7c61b2425267ea518319133d26b609a905c933f35bc4614991ac621aaa219c4331d7d25ce2d985fd0ce50a261ae8da70e7a0a2436d86e10c4a370c339495b8d2e06524a5c18b237635346cc96c4927f1db4315899e8b5b1dbc2d64145867e09840a288a4925f574c3df424383ca06c4121962902c124b619b86070ab21d02493c4d51085242e8a683e71f1923de19b8607031d23560f2835911a923be49d915090e7355c1848db88e7f1a3439f48698ed21b3c43f4861916a1e8435548598ed2532a2cec6cf0b3920e6274896c8f971f2c4a341f19ab207c437647b186ae05623c9c7610bae2ae4263c523098d1d1e36d828f02f6381a396c1031781131e31584c68d7b13943df87c10f9222dc43188b5294257042824695a892491a341c2db136100362498013001a328a2fcc0492a7915b6927829e83e31edc312933f1ab20d8c0a387250cf61a0c8ef831503e23c6c3a345658236046452940ff8662175c42c86331a1a12b463c80fe8a9b175c8d3860123be04e42a6828e8a3318d42b644cd8b820b84338867312d2) (q (ReplayFast.packedGroup 6 0x477c9e593b91afe1a6498d822f0129053600b8097003207c40a681a5181a2dec6698c4f2ce6208466b828119a106960c58147066e1c8c132835b1d960b6498d8e4d02ca06dc0d281ad260e075a0a6d51303160cdc0d98363102a1edc1c682b51a321cdc29f813704d215b204bc019002e062c0f88147066e025c30093cb277235fc98d814d02ca08be2d580e7224a23aa0a6c601277202cc0c58d7f0cd63aec256924f01c6059a04bc01903e2005c04b8c0d16f61e2c27f94d50316051c19b814d2772350c059931b045e0a7c0b2949b01ce26e2117d24f111d05363998019002e062c19b8345189e3294b3988e7104602843e0814c812f051c1ad8749012e1e2a0f8c01902de005c117833703160b8c1bf96ed094e0c0c34c91bb03e22772117c01902de005c19b818b05c627ac4f780b3045e099c083422f85c627ac0c58e4d288e1a6435081e9012a07c6073950728c5078e8dd82e71e1a2d4c72641b3aa26062c19b91f10e72350c6bf84ad096a1a6498d873d0eb2066e2c58094829b46ec41583092851025e3008a0903d20c0c30093b903160b64059891d24de493c0b281b70709005e0a68169179600640a6801703660d4c0f280970336098454887f304ed066e6018a5b09aa5894ada409799ae102c0d94017829a06cc1a9801903ca087419b8723002e1774066856711aa27240cd81bb012e243ca138be2836700640a681b30eee10f42cf86010a2d06ce0a681e303662f2c00c822f02d2335c17995290032335c39091a70996180419b8c0d04c207c2117d1a7095a0cdc3bd86011b4a477c2d6911506ae4d0a0d9c1e3029a08bc0d98ba317ba2f8c0b4827b149506ce0f1814d04fe05a417981b3184633e413d8aa685e726dc51c41b385e606cc61042f38646587c47d87bf2c122a120d9cc030366296a13fc1e3045e05345c88cbb184e54a426a816904c20c8c5558e51022e1efc8ce89f11fd9090e09b92a8845f47040a641e38032053419b81e30ef657ba0f1c14d02d2078c04b8b4117ba2f7c5f18a4b2c9a186c5ea92c52942044446087d3246202f4247849f176d025e6528a910032053426a81f3048639443df88b7233a0d4439094a1069e48c46e4809704be0b7482440978aee39443e1880b06e6040c191963704fe0bd40b985530cee025c2e6822f0f2d090e66b81e3803205343b2854d024105360a681e3175a00640f284c517de102c634816f253603441af832518b1078e00c814d03c605bc4a181e5066e4814068835f0c52091c12188f70329078e5e58019029a0bcc0f184c5098e07940b780d106be091c0d0951b11fd131eaff84e285e700640a681e5098a0bac26395ff0f16138c0b780d106be0bcc5ef8be3064a22145ea42f384c20c6475582f289c72e8c40b8c02898f102c0a644c580325a2400b44a581aa0ebc125440ba8d600620f8c103064658dc0a881830f7e56a410940c380c6138c06141b3a94646b445d414d829a313a0bdc47b071905365e58ca509aa2d9c19f8b7a81ff02dc6af40199626006407f962b189e053407f84dd003217fcb6e817b03660c6c1a1836d19a6303441081f10d6e22dc3a28619130a50120bdc01901fe58ac62781b30032053419a80ff09ba17fcb6e8723081605ec0f88cd28817006409c80fe83e3221466341b38032053419a80ff0d76335a0bdcecb1b16038c068840a827358ac0b740ff9626006407f8773029a1a74173845a81ff03fc00c814d02721dec8558169064e32946068a9109aa02acaa0940281ff053400c80ff098a335a07fccd70032053409c877b215605a407f84a5138a30341a287bf233a331c6bb8a908273313c0bd814d036605bc00c813919ae0cd43db84c50c5607c209cc14d003204e466b41b382de06cc0bdc31b068605ec1b641b380321d840a3814d066a1c8c263833b2bfe0cfc1328ecb17224c9c0f580d10365133645d87cd1219131e3b08dd5197512965c68b91098a554a238c6352755115606494de866313d4190cacf0a61043e9928437021e1d620a6c14d16250a86994958e829b0c8400c82a1029a58ac0b4833119ae27143df919d28062a42198c10902d258ac3bd80ff0dbe55fc09a8327138a2f2c1b9826116f6040c0f083451b6a0bd2190c14d18190a8658982a117950afe12d80e88543313c00c814d02de0afc1908c0d06d609445bd82a12b72271215fc2eb0212040c6e28c0d067a09840a28b7b2b3a405c15f88232c42335a15fc321101252543f6414d803205343bd83312bdd0a863b984dd0bfe57c4426847082f72834411414d80320a840b7817b057e05321c6c0d327490afe669831d02de0d0c1b68821116e512c4808cc685431dcc266417b8032335c3b085d7098e05bc6ac86db051e05ec6894019803233420fbc0d509ea288200cc01902d207da103c35f01a2051c27e8da30812277c3a3414d98ca2404aa8401996262a440b7814d05420d4c00c8777240500660b782a1029a0afc00c89bd040e0e3461194030fa62304a308a1519cd0e366aa8c0c840f081ca0187cd0f82355471e8cb6840f0d4c1988c03184617941938e3d015659343df87c5182e589422a87f503be0c240f683c3040e05940c192a48543053415f801902de0a843bb931d09ba0e343ae9403141a1f321c6cb91165632ea150c2bf00321c8c4de861109ba09ec2768c231696) (ReplayFast.packedGroup 6 0x483c96a8267037a04c206ec27302a2093406e812786a6056206ec12701ba124c58840dd824e1cec09380dd04f609cc0a88353033a144c45589ab2c450676249962313560ca445482a71815049e06e8127163609cc0a895e304f609cc0a884d10a2e2b7c08b825d07164b143e6864b2ded049e126950101ba09cc0a8827b0916049c67189ab1152467412e8c14824f0e6436b819d012a1ca4093448b84f609cc0a88517091626aa28bc49b081b0c44643419d865a1a7c65840dd802610340098a1f049a145c009827b01ba03ec0ce950d152d06763e488b513562a5a06ec69f04e60544172832d0026552414e8267033a03744d284b48a2f0934a80801304e605441d78985096909ee006824d04f61266009939c881b124c547424d801a476413981510622514a058c1eb01921034058809e819b033412641bd819a06f20dcc49d1821049e1328353065a24cca0f81bb0372049c26083278a620022188c0d5134906f696f824b037a0c42009c00d04e605449a2801305ce0c9a17ac0d106be54dc0958125125214c417a43a981161262193c013064e0ea4139815100261a7c34b83af2da50c9e13981512b0e09cc0a881690a020c9c3c4430781ce517c05a8306808b0114a0744ff8b6216f404a4013802611cc8ec43278e460c9a243c6e9090d1336196862e80274724139815101a20d7c00995370256049429882f5123224a2229c1e506664ad2193c4dd040f28b41034307808e10d217ac1eb25a50546249815084ff1c9427d845282a308bc061827f060e054454782f5065a54748e482e50f02480c18096231b7e333c26690ea82a308bc13f830702a23324193832d09fe47241728ccf25f622ec40d962289ff1ec48e4432781fe00320a8c0c3045e09fc1838a8f001a13fc588832d23920b9466484d12c460c9c0f0834b0e3e217c45488b1116614543fa837304be23649e6815089ff09ec8e4448b91562522232c5b30bf619ca183c465002609fc245822f069613fc2a782e52a021e045fe83070aa513fe009824f0ede13dc6cd86e50bf616d4a29448b845e0d2c196848b09fe153c28b896f140a186c4a492c509361a0c08b8bf48a2f0d2c009848b0a9e0b94273832d134a261405e861902ba1f343e8919d0fa61fec46085170ee2206c58d454f8026139c4fc945310e2269227fc48b00260d2c273849b09fe23043e9815d017a10f44d28c8689ff13fc13d8ce32946336a27fc49d13f2528c66c448b80260d2c273824f09fe514c4d28985017a18640ae87d1233a1fec28b848b016e2c2c36c89fc8a2f147495e44ff802613d42a7824f1b2d119613f822f018613fc28b878100260b9423284b48aa719bc33885a902e115363a984b48a2f093c009827b152e0b9454c8a9325f622ec45589ab065a206c50f44ff81864bca15ac32d0569138e3188670898f37c457644c58ece10244b8863109f63f6c69180cf08961b1c48481710cd112d624d8a7289630cd435d40b9816e279c20493c729a2524c01483c3017112b630d8700894f178c19489ae891f032c226443d89ea1c8c26e843913e5102e27a94a8868b0d1412a825114490d16535825314310c96341851285eb58ac006422f967a030c622827f0f6228d42498b79001a09ec5c08b83001a0b94196822f11e62d1a117c117045e4b1215ac2e32a4909fe061939c84f71374258423983ae258cb4340c3818608e2101c20311a508e60b48155ac5e00340698169134a5b5a061c0c3167a00340aa80c301a625c411c833f179a09549bd8493138108e64d2833f179a09549bd849b0ae1055600681550186034c27e93490c3208e42498bda84730c744ac415589f2030c0aa80d30c2e26949a4861904f62b4c05b814f0e964ac413f8436829f02dc3019695029d030e00680c30472124c5bc42398186034c4d28c7681871274061420389fe0d8c0698617071a26943f540c38472003406182b504060bce2498cca8407080c06142b5866a1d7c7e6800c81870034061898306ce140415a878d23b235643db858b016e1b642fb93b8856b0ad405b82e712950ad6b119501131a02dc1b180d30b7214fc30483a327a9030e0aa8983056a0d9c280878d0f6e186406184cf067e2c5ca2b8cd881870c7419f82f3166a0784268937b01860dba15ac2b52c46134419f84931992515c58842f384a2095459842b5931a1b3ca80863d0c6e14fc6f382e70b761c5a140c2d911b508e60068239016e0ccc06984fd2692185c2c68d3b016e180c21b8d1d04ff1234074427b89a20cfc12881e1114a4dec061c82110461fdc07e87c1257a5a6c0498035018508e600680d30472034ca978619063a256458d423989a20cfc0aa825103c222949bd882110461fdc3e0969b006a028c07e80c30c3254bc00640c3846e08e40ba80c2845f18644c28c7684431d4c5da41f1822e266c0ab82230442522a0f1c7670c6619c20dbc341134106ce0d98d21121506ce1ef83eb07da3df20d8cf8d07b23e120d2c07d026504f609e904281130234044802880331d448a04017803203fc00b4097a056050c7ba401780320cdc391801703e2051c04b81e5240a03441af90af10ca091c97381b102c1025e0f88169012d007e00f900502823cea0a6c0b31e31025e00c80170316025c34e82e724de078a04bc019002e062c0f88147066e025ca89814d0c02))) (q (ReplayFast.packedGroup 6 0x3464945ab801a31a22bbc00d155515360068cfc8a2f003465d4505801a340a280c00d1a01139e0068b9089cb003459644dd801a323a268c00d1929133e0068c74896b0034648449d801a2eda24dcd830add124e2768906892313b41a081172b164924177956e807b0d0c01e404b8bb217f4010804a89170794b2191c484071b8c10144878f2a01444e3443d89b61dd428544398e4e1ca404a440d85ee4f22198c073078d0ace69a81fd03fe3e9a154c5830aed09766f88967173108be12b881e844302dc71442138142255a0ddc00d1625006600686130031060688590f51ed20acc87d415589e2132209cc3432895030eb7885e30bc22c12009c1e506661a944b28210801b004c0c0800d02aa030c24d81388303124c5e48155818606ec0c0800d0b5a055428091d90e765274b5188330f925b0c45a87810d2906eea4e87c10936060400680c30376084c4198311129230d40b484b4842700340618155062228120ddd49d09260c8c26881550a021cec66488330d7a5b0c0b48a8e8303060424d800d01861034b114181818606041a993e1001a030c28091d90622154a0c3c131090d060600684dd0e46030c28085aa82a302dc8f2413986222ed2025c1e506b227240c081e506b227248eb81bb0096061c10940c3827205a40a8800d0442139409c80c32da61864191937116ad08861108151801a05441a6813901865b4c30c8d2511e9054609c816902aa04e4061949d0f82208c4148c56827304e451a822f02720544006825d148e127454a95bb09261efc54788b725f61534549425d845e04e40a8800d09a2291c1a6949d16ce1efc45b92fb15262994b158a96845f04e40aa8a988273097409c822f092652743e0894916f1097609c822182aa2e0a09cc15102720974006849305520cc45e4849d093608845e743318212139c24986cd06961404a4e81030f7e1f0497096e5113e25244ea81172d86302c16f90168553133c249833112921f04728950d179a186c09f92c484bb054400684e70696055412e8bd3293a281424587be82730aa421c815102722f44a4e87c11292588a21cc4d102a2124c21c833112921f047288bd08873003426e872309a2054420483311292102c27a843d0f822b3c0658e510a6200a490a849b073e2ed2198cbc9293a1efc45b94a319910aa6154815504ba338c198800c8553055412e8ce3001a137439181550812102c27a843d159e032c2988029242a0e7c502425d82aa1cea09cc00d0a0204e206dc7670da2036a101ca0b091106564ee8e8082ab17340aa81510186291c3668155032a05445d44155840600340aa8767055217720aac5cd02aa13445b3833f16fa52743e488b504ba38540aa84d116ce0cfcb2587c110c6124c32c850509c210e400680d30c2e2de41dd8c76887305542688b67067e1b3451a425d801a25340aa84d116ce0cfca4e87c110464b8c3668493001a080c2488a9716a224045c44155832a0554a4e87c9116a10e470a85d90f7e4674249800d032a31445328c4d135609745768beb2dae4f541ce8d7888730034101819509223152101c2030a2e003428080d3092610e44f24517893a134428b800d129a2e1c5b34517832a484213dc34104f50bce1a08516840700340ca850104060bccadf8501032a00342498ccd040717741b182028bdb1e343f045dda73a06560ca85cd929a003228fc3570b6a18fc28f45b583ca0cbc8f296db1a7d06560ca88cb001906560a881950b6a093c2498bc88b6b12745e7419582d20654127876b293a1efc8ce849324ea2a3c12e8c0a832b16d40b4949d0f7e4674adf85010ae231140ca8a948b6b124ca4e87bf233a365c3b5824f02d249d4550825d18390656273834b02ba056c4a7945281b70d7406d8ee1247618942e091f9032916ce2c482d08b6301bc099433189ba1c8caf5840908160cc22d6c0d50f1d16ae103816e8b530be4955459faa8608e4476819f0022482a232c63508e20354b5e42a988ca0aa22a4c0b70c160cdc8e2427184e218e42a4458d815e17b22bbc35929710106020958c8ae34764514456d8a4e261a297c52f16e1154ea29940487330d041cc44538166114a205c0cf0815153e27386628a8708bc5a0415184e60542057c0af13cd0aee27a88e8856f0aec15b44fb89f6284a28ec7a3000509f6346827c8a2f0cfc51f44c590424cf224cc5e31989122e8ce8d6713490e661a7834b16bd0e2ea6384c4864b044440242a7a75a150c8fe4007a33a1c841a78177000d05660ac89ec84530d141144287a25a07f4870427b867a297a126cb1f13a62c8a0decde9161d06e62dd8eae833b1024a3f41598e42376a003d58f000e48c2093d3570b1e524a06ec6d318950336392836125ce0ccc05b80cd2db6247a066c33303ca02dc0588453042e158c066802880270034280827302a2004c06e816f066607941a9814b016e5b6c14340dd801a126409380dd04e605446ec8159033a268c16b8265065a22444fc419d82b2037413981511bb247640dc8977068e153a0acc0dd04e605446ec801325e5049e06e962b04e605446ec8d9681bb0034009850102de037409384931991049e06e827302a209340938cdd049a09ec06e8cdb162a004c549950102b20cb4192415985ca0cb4009827302a2303c08b825d258a4b1c3e6919d12de18643578dbf0a3a) (q (ReplayFast.packedGroup 6 0x81e30287e482f705ec88e83eb223d05ee1f283df2255004e3ff8547122e06ec0bd84530a8e05a4009863b0d761a0c2f08d2c82f705a43a984530026151c10385470026114c1c0833f02f6151c26b922910fa208c2ec87c1029a5a6c05080d3081a16e20bdc17b08a6004c2a3816906c60c7c1c08207067e165c28b88390e71081e32382068703191c12a82078c52081a1b1c6110d7616ac274873683cf0ccc10a8873042105ee2a387ff002613f42a3801308a61ffc31d84d702f620541c093b882f71ffc1b1872508a6004c2a3858f0c76053442581e702f518ee32384d7040e18a42f082550ff1163e3ff80130a8e13f62ec820688a705a43a980130a8e081c2ec80d309fa185a103c4d7063e1cbc6d78207116a03ec3d08dd32ce61e3c109c2d91bf1081e26b831f0e5e36bc45a81030f42374c2a140138b1e084c3bd85470026135c103851708a617846968662840f084c2a3877b0b1e135c41984530d29004e6d1835f03ca34f403d8d630c8202bc27e80d1016e185c6b480130e8e176410383430996246c34a458f900e06ea109c77b02d216ac40587730692201c3198d6306be079469e858f0a8e0cac26b871f1b4602bc31d807b10ca1a0c4e6801304261aea432c261125e3942405c1692cda5b0a403c5470ef61ffc26b945706861d1a3ffc1690ea51dee2a381690ef51fe6b2586968ef7005c3238d8d129a51ac41f877b0d76219468d477b8c8e20fc26b9667116a1e843bd89031161151e00b874888a7368c1af81e51a7a01ec05784530026151c050881f2d8d185e05b861701d24f541fa889e8e2b20fc3f8415d86561c540ae47c9987e147c5328ba91dba3132256ca65095a315a054c7f901511ef619d820f16e5018630d94a3258a55b403088ba82bb13b4390815c8c9319243de91390caa44da3dec6490f7a193c89a47bd8c9619223dbd06102823dc20d8c1b107da0fac1e98f86836306c41f883db22c11c5627688068db3227414f85610ffd1a96839906f079641a22f4d121225a10647de45cd86824c1228fcb570696299226eccc9092e336210cc3370bea0862267c31d13c512a607d8dae83e3005c3e440fd83e203f224cd5010b3a1b3c38c87150ab214fa1d1c1611b250e4e35e82550fa10c367b183e707b643b217ac16b0ec105762f0815c85db0d047988ed2851b005c58c40fd822e0bb425490a281871de426d850a814f030c58c400790be346c6d788a9014e03f4003427d8a46558212ec4d9271d08267a58143200d06f60de82090bca1262104c8a7197d05f65198a1d0bc62a2a0b3c5e9150d0546186802f052d033600b81510bba176426b80cd126a34a436940cd83ca0cbc05b82110306005c2ee832b02a21764a1b86cd1c2a22bc40581670f06033428f86d304fa1b7a0b3c1e5065e02dc10896db02a2005c1a9837f0412057e36985dd2b7e1b32095c0b71295049600b878c80170d8c1c68167002e089c0b4878d1ab211cc2418125112a04ac41f852504ba44f48b78f9921b6127c1758143250e412c422828d0f5a002c85e412b802e089c0b4878d1ab2120c0af84f90c2d049600b822702d21e346ac8483024a057c09581670db21edc1b1872508e6051c1c9817d0a62266417a83a310de137435285cd122e2bea0bec0170f1a20fc292913d22de3e6417583db0286064c82590bd050600c411f87bd21b5059e00b822702d21e341b184f901ca022c047816702fa133c17a81eb107e149412381c72279133e1b181670f1a35643f588950c2e1e3441f8525099e444480090db04461fca267c8cb10461f0471e825d093e133a465c77b09aa37c405586bd144e1dba3bdc7a30ef63c3c35d425d8f2e1a8412e862e91632c643198f0f0c7d15ae19983150b42259405982f882bb0cac4a38daf1a3622a401a919d02ee056c2b5815c80331e3400c46578cae3574329865b23011b1e2ee86c7128e1b92314c6290bc218aa17cc2f92921227e05b843728465baa05ccacf08d614fc05c489190a61182447c0b70c0610da234c3e308d121c639188ad2d550036006928a802f003400b4865801a26ea3a8c00d0ea111a6006846890c700349364121801a0482426c00d2ca120fe0068cb4903f0034aff481b801a548240ac00d216501960068064901300348fd47f5801a244a3f9c00d15851fb60068a388fa300345c74461801a11823e4c00d19f51f1e00689fe8f87003467f47a3801a32e23cbc00d196d119e0068466894300342504795801a331a3c7c00d16951e2e0068ba28ef700346014777801a2fe23b9c00d17dd1dc60068c228edf00346124765801a309a3b0c00d19011d7e0068ca48ebb00345484755801a30323a9c00d189d1d2e0068b7a8e93003466a4747801a335a39dc00d15351ce60068cae8e6f003462c4729801a33a2380c00d19d51ba60068a768dcb003454246df801a296a369c00d14951b460068a688d9b003455346c7801a2a9235ec00d18cd1aee0068c428d4b003461b46a1801a319234fc00d12a91a760068ad48d2f00345e14695801a2f2a346c00d17a91a0e0068bac8cd700345ef4669801a2f82331c00d17c518fe0068ae28c7b00345114637801a2c22319c00d15e118be0068b2888bf003422f462b801a2dba314c00d171518460068b5a8c1700345c64609801a3342300c00d19f117760068aa88b9b) (ReplayFast.packedGroup 6 0x481c64480ed1126049c5fa818114e6563c3e7881105620aac35b826117750606171818114c629ec35b8825062e0c7c18d829f14fa286c34c81948303563c3e78811056212440f8412791260c1417382e9024e29545f48bff09da2582093c1270556204c3e9958f14e5049e1778261148a16d45d340ed814a1ba42688777024e2134ac780ed0f9e0b9c408949f0939049e37484d10eee13b48c4924881eb0afc2ca8593024d002e15f82bd01ea071c00540f589ee01ec44a81bf01ee04c2005c2bf057a03d4173818128d605ac005418181ea0af403d82bf09ee0b9c0e0836105c609cc39281c9259e481c0988023029203dc97381e327ca08f439e92350b42120c19a828b02de06c420180e3117a142464184c903f2149421485d1082a14f42a081b10302062485c865b0ca6411c8ad853b230d06260018f5703121f7490d883710f238948a1915310ea45320c0c1b103020b24001901b0a7643ba164c2c91eae062444887da83f3357432b84c103f2050c64286fb1ecd078e392836125ce0524011816f0e4a03a40aa80ba81eb0afc0f184f7057a0d5c7ff872500f60df41bc94b30eb24f9411f863901ea203c29e8315259e14a20f1c2bf057a0bac0f1851517f6028a28ac4f700f604c407b81bf10b205ba15fc2bd0c5214540e381c91be6101415e86210c5e182482a80d5057d18be15e8013026914560e481c70806145415e82f50269078e0e482bd00f61d9c0e0867103c635d2314c16b026914560e481c703610d2631487d0855b1adc1a4872104c222dc406961f0a2a1d1415687ed03be52b222ec32d08b9181633b85cb0d822742300c76b0241177e26b84a700c116e63bc8e548ad7159c2b545b589da20122d6c13f1009163e195897e8af70c7c19486328ac70c8c18e868285274784149454d8cc6355433545218a0a1dbc6aa87c289fb0d1c28a81df2ced130680e8655203d0d666838ced18510b7635283e107aa4192025c16d00950b269d9909083f3442c327911283db10e426041eb8c5e178c300404b83d61a6c02541eb85ba0d4c290837e80970b740d7801706b20b2402581eb0f06234438181d71bde05ec3b041eb85ba0d4c1ac84fd061236ec0f581ed06f6005c0d7804b02d20b24b07854d29a603940ed81d503f216dc36e92cd033d15362c5854d03ae258c0cf8a0b269d13f60d780171ab6521c07284fc8a9b1c0c33287828a430bec49040c9892e1ca2025c35906a60cbc0f28e5f23ae038c064858b23ca158c2da804b2449143e0f288dc86b30b741ac44f9a20e192c88444e989b6005a1acc3590d4d0ace1599570897b18f496284e482ab1364204815486b306bc1ac8883047e06b222ac939086d0fa6334869d1be21a5a164c3e908aa0b2427c445589d205b400b816921560b5c1ac94f508aa1d3425e8e1109fb13f43c1870303b513f633281da897b1d341ac94f5002e1b5c3c1866503b60394021824703d6282a22ac26505ae05a4274816d002e42aca3b8455097a4aca274c32d215609941f4870505ae05b400b84e888ab05b400b82d7065a1e0422a84e90d4d11560b6801704ca0b5ca3b8169065a0d6422a92b31416564c02186a7059222840ed44f984ca0b5c6dd44e984ca46c225ac01302dd126e292883f2259114e2298143027e3cda229cf9d02823cd21dcc75b2c650e066c1849b074a06ca1b1c57b27090d7e866914307723dea012c025202d0d360818bcc84c7098c81883e52079098e1ec83cd206908de1d295b30a1d086e171829683e330eca588c3c8347447489383d11ee105e60b580a482eb0534308834d0b5505361a1833f09cd03b625a84d10d6e1dda052c071002e004c06981691b161d4c052814d03e21dbc334822706c603b40a2c8170f4503b62d680ed0fa2051458c414d814a05a43a98071020320bc34a40a582d21d4c0698d8b00262264113881e80e301c4051c0130c1101c6113801301a605a43a98d8b103e028c05780710a9a07c401e87f101421764206814c80e3034c05180af1b1605a43a98017282a062c0388787014a040434881751b8235fc0a6c14d125105d60c5910f0e62039c6a289288203034ca0a8d8b09f218848fe81be80e31704173924b1d1a01c46ee40a5802e207c3e880a50fe202842ec93b881db26940a740a38146004c0768609268a1d2a076c0d31b1605a43a9881f0026005c076871503e103b605180d31b1605a43a9881f002e03b4074808b02021f443f9862b014a1fc40ff8fdc82030d7c06c892881db028c0b4875301a6005c05080a506be532431a94df06120becacf929904350296273803d0fa1028e00b81690ea60d8c0698d8b103e09cc3a38547046e05e400b831d02d2004c1c08821104622dc28a87c1115659ac0ba950d1a4e385441880ed0202152c33c80a30c7e098c2ef8520814705d4491861d0f22068c44080a3014a4d1a11bc1e1037505e60b4875301a6362c2298017063a207c1c08823115613a426b93e30e5e152c41f8679002e0e0441188210fee22dc0bc821d103e09cc11b86190c3e1874a6888571bba226c34986f30f0e1a4211bc7c11a4e028410e8745046e0944074863f0c6e021c35b8dbd1bba18bc17390c689d3005c0b4875301a6362c1c088210fee5b4c30c823704a206ea229c017063a0d8c40f81690a2a20841c0c8a511610d8e390871f0a09))))) (q (q (q (ReplayFast.packedGroup 6 0x208c16a820d14d62fc46358d5518d908363de925c8417329c4158c6b092e316a0b2c41b265d0076071801c81f3005c3ba943909d224b4137401d841a005c2748337003a47c43d380a1051602bc0b580e7041649dc15582bf080a0efc01480f902ca062c2078dab1d8503e6274892d01fe005c19b91f10eea1d8c3d3816d0d5219f433f80f9026a24ac14f8293187e1fbc5e0429385260a7e1cc8b7314c90a4e47387c8841b005c2748337003a47c414584f1015e1c8c07180e704160aac15f83bf0ace00a407984c9081e130c084420b802e1dd4a1c84e900f60a4c49681b2803b039c15880170eea0074106820b0c0e0a2c0579439056e0aec15f83bf005203cc078829e8577038c14942b7802e05ac39987750ec617640108607051605b4057943909d20cdc39192770212493c083953f25fe099c2b582990526035415d82b706c90a4e03d826f03650076158801728720a2c3038775003a16340b08293077e0afa149c07b04de039c0d9426fa61a23142e3401d802e03fc30387630eea1ccc1059439066e007415e826f13ba0b1c03d80e701c60a4a163c3bd057f039c1fe42bd857a039c93b426f84de58a49df82c70dd50af64af807b01ce038c0d98381261a09bc18942b19002005a155c3bd2a16160c07a429f802e17d43b187750e664e8c08489dd1c9a211c29742938366429c986844e851703fc145860707590a2e19b801701fe50843d3428980220054463423d80f613bc9ab934d0a1603942258503135108b6855812083ff56fc3e841f182062b4a0d1ca971be2287a0cec4f1033905c62fd81a302e106c608486130ea2054c81641a3887259820cace65032a3ea40fe8fc6832b07ec0ff90a8826f36140b8411f83463dbc7b683d7223504563bc937e811b05ac052808c82270a4cb318866811b02346d140d1880606c403d408d82d6004c3048465011a3c8c09b816b0026182406893450c6a358c05d8998811b05ac0098609022616fc08a808d1a2e4c0208ac16b002618240918518822705ac2b840fd8bd23ee420b8fba81eb0ffc070c9a900f5037e1308341063203f205fc4ed0c36528c40e8253117e1fec178407b80f630d40b6876080f7038406f80bf05ea01ec64380f525d622d43d08dd30d5628c207ac113017e0bd403d8b610742095407a4113863a044c19f80bf04aa0dbc41187611836321a089c2f500f61d84518822d16d103d607a80bf8226322405f80df9d8a1d8205fc115236e037c64380bf00f61d841b78afb16c6208c1028c1b18e104560898c831912047c64340df867e07c205fc07b032a02fc64280df16ca326419f8251063e045457e40df81be01ec5b141f180f61d841a0816b1461047e03d8761023e078c5a140df8ec2037c3b6833f04a2047c58084e30ec21db40fc81f11fb507e62f886250cdd07c62db8c850a7a125c64641e38eda13cc144411f8ec21db43f885d91f55037e642807b02262dac650833f04a20c7c581873f01be2efa05fc113191201ec5b1811f04a202fc57d411f8ec2044c64d807b023e2d920cac07b02261d8464194391d8a2c0c1288b6a822b065406fc1150316327c5fa407b81c2078c03d80df03e206dc356876101c213cc3b1889718f507c63b081e301c222f42798897194d078e06f879300f506fe3e088232d7d03860898c8881bf044c06f85c90ec1037e03d8761117a037c53c80e11d8a29f2070c76113420cf40708bf4832b326439f8bb880f70bd4089807b160629fc0f28341032a32842a48c7d037e2efc47380a1237506fe1a08113032a32842a4881718f906561a08113032a20bc5df41958666264203dc761103201eca358b0080f71d8445e807b28d62bf203dc2f528d61d8403d8a1a81bf368c06f8643290a0eaa08ac2d91301044e0898195037e04540f180a915f1078e08a831d03c6562c5fa41e383c6045418e8343227e1eba0f1c113063a0454276896d037e02a45b041bf832a044c17a876109b210240df8a1b044203fc05b8a7d1836208c6e98a31060e4c020dfc9530ec10656089890318e21d8408983432dc2208417a86b114e5044e64181130ec250e41a18afb1baa1df46384113822a321c18f84ed0ec2044c2778c832b162fd40ca8c850efe1b5c0c48325091106564ce80348227044c08ac76102d629ca089c31d252a31fa01ac31f06860db441088b7294213b48ce8ecf100a208c45587c12a1a38544188d270a961a2401a82a5022a044c04986b30b961e620c4c4af096d06060b5801682ef108c00b415382061a52093c2dd20e6419c1e7906c823f047c12a8c82823f1da47628e2d067e320c07acc870b2e31c203dc341063e03d403d836e81eb06dc41187c11156349c9758e1501421b0c57c407b836e095455d831f1e1e2fd403d87350c4e2c0a076c4eb06820c7c38f82ed06de2084411919d02ee1f040ad8d27023e024c0a9407b80f6038648b8a1b01c2208c6e987e71461038645592eb183629c203dc07b10461aaa03dc341063e22ac97592950daa31ca005c1c7057e0724b0e80f5057a01ec90581c7057e072400581b103664f0c23e80ed014a4b3c6ff80e1074e4cdc98040e181c23bb41f68d3881db071c0e4800b03620afc23e81b3057a05ac9678dff074e00040aa400b857a002c15f81a1022203b40b5811103420af415f800b00f603d490581c12412) (q (ReplayFast.packedGroup 6 0xeac4be8a80875702dc8dd83a7905e291a1d0c3430eba09546e9859719162a02101c46d04050e5e06a8e351c521864afb4395a2c60aec8a743838026005c3a481bb0eba1d1c26b84a6870339d43fa84e500c218f21bcc7010aee2c7427343658ab64c320cdc67b03350d8e17a8c5286bf13c424741958a3a0b140ca4085879202121a2c3c908c10cf61e48466866f0f241ca433187920e5a192c3c909410c6e1e4838286330f241da431587920eca186c3c90b490c1e1e4845e80f70f9c03d42ff87ca01ea17ac49f00f50bc61f1807a85df0f8403d42ed87da01ea16ec3db00f50b561ec807a85930f5c03d42c787aa01ea162c3d300f50afe1e8807a857b0f3c03d42bb879a01ea15bc3cb00f50ac61f8807a855f0fbc03d42ad87d601ea155c59b00f50a9e19182ae853f1994281420389ee080a149c07111f90a2ea8e860084370cb410d41b985ce06e2142c03308d1093e0318362848314d42b6423789d2130a118c47f0d01054617f8150845305ac009421789d25aaa108cfbf002d083e21c85ee841313b426b85ad10850666129825716b101c61048bfb0dde16743cd876900e213dc3678109050a142c43f84d9259e08a4a638211284201eca368199069a083c073840d299e2c5428e823107be40da107c23704810666104859d050a13dc3b4850b09b2531c108946d0d9e21fc3cd8bfb033204c4011822900f64b3ca1080710212083c377830305ee2164127828b042e0a4c073872d01ea116438691328527085c073897b01e90a2e29280bb299e0a2c12a825315d90a2e55f82570a3a11645aa42859d8a0822131c57f0275090681983e71e8108de1f683df1e7d08a610487690d9e17143888bfb0f3621fc9679421011e478a107c20917f61e6c3b48071049e1b3c4348e2d0422083c9678bd7284238340c4904520724b0c10cc3df00f5083e108853304121bbca6387691c5a0cec038820f179a1d5c653421184121bbc180859d0ed21b3c38886850b7614fa107c2090dde1b3c3b48e2d067613dc343850b0312132c96191bd00f632ac22c9104841b1b4c41785dc84130824127816e84170394255420980262c1c30441c1896a18220c6c32b0e3e239442f4071831a093c038816e831b0b9c0c641b3868a08a4517418d8ed212620bec775002d059e19584d702ce1b3436f85770da6217415688a882cf059c28095bf0cc5059e27681670ee256fc3c54167936a153204ec17d02cd014e0298569013a0eb2079c16b0145027601780531bfe02742b4848d01d2070403f81c50a6210c40c680f3088a4cda079c0f301ee05ea0c6c1b30197195c6ae820909f10276017856900a607146ff81c1113a02740c6848d00fe111c065802901e605ea0c6c4d9085a112433686490c11027644e802f00a637fc0e08569091a0714105809d041a03dc224818d02aa10b433686090cae3d7a106c05300fe25aa086c47d090210a204ec05301de0e2404e82850219082e12082c50c4108266ae864f0caa44320d9c66d1c6a18220c6c0f7088d022e0458087005105ee1048127827e050479e40ff828235c4833405580aa04fc0a18f4e81673d1409f8f5080ab40240a08f40803b13a400b84f1003a02cc0c6821502f6005c19b801d016606341088303041e27d410c82f9042a022c07f816b02da50e4274945500aa08dc36c81b3024e125c5e4820b16f23134547899f199d06ce1dd961d09fe37043d292cf23d5015602a807b093e049a02ac01d002e02cc0c6808b00aa0cdc10880fb0606083c07f816d24ee049c0d984971945049e00e818d066e02cc108801728aa0c0c10780ff02d605b4a1c81268367125c6268927199d05ee399850a824f33646708c53195202a454a40f9860a005a078c45900f5007600e80f101d2023c078801709e213a409380f90a15049e00b84f109d2142c03d801d01e203a4145820d00f6007407880e9051605ec97f806f00e6049c09f826282f7005c27880af1d8a05ec21e807b01fe05b419b8029031655d407d849f19521354670884318a505ee00b84f11d8a13a4285801d01e203a41459439066e0a4c3a0860702f60a9c0d993ad23fa1904235833082f701ec00b801d01e20424278843d01fe03a4040828b02da02bc0bd82eb010e00a497a8111093e2f3c6548103064613548b6429380f608363998215039a05ea0d9c2a7075e4eb2078c01709e210f4072828b01e203d620281b300f503c607a801709e208342c3844b097e16142c480f101fe039405e816b05163b141fe848500f60c34149829f11de24ec1af429f88b2194c659956d15050a4e1fe826f892a01ea11eca6f18c22ec462583991db9083600e8d93002e03942c696db051650e427483370e46283c2e3846f088e0ff2078c0f5002e13c421e80f081eb03942c6801d2db60a2c00b84f109d20cdc3918449088603d42648d930b0611bc50740f1802e13c427480f10a15082e6288cc919ba221466c411f94d6046462d40f181e203942c6801d2db60a2c2748723041649dc236807b088e047a078c0170ec603fc072858d01aa0074b6d828b287213a439180f1041649dc236895f00f6111c1c0823c8417005ca1c84dc81e3005c3b180ff01ca163406a801d02d65b6c145816d015e50e427483370e4603ec1c480f301e2111c07a91eb07fa364c2b781cf0392082c10887c10606) (ReplayFast.packedGroup 6 0x3ce265886127c5034e67080d319bd03b66288cdb19ba034e18e8208811342ac0b7404582de0d6c0528045015e0e340698129024611ec0b080e90112373c16d84ba808b003402285050cd20d0c0768144808b0d6c00680af011a0e34069814d0252048c23d8161008a232410a40ed81e602dc0698999029d003608e800c81b73c24b5f400d8a8e03b406d81c1001a04020e0c4d70e561b44149828081db03b4aec80db03821a0cadf86a0838303b4aec81c12b7656fc3e0860b104620a20e0c0db0d2903b630480130c12036c0e0872b050603b4368800d041903b626b8281122e1d2c12a80ed0b9a040c34642818c221a0c91087368383070400b86bc8383036c2b1800d06da20848ce801705060a142ee40db838205bc06d82810ae10a163e88b1d0e510a0e03885ec81b70b6c06d4251802600f408b8754849f177408b876e848736444a541859d1a235c0a5818b0026191c0f98273002e17743b787d1022e06146f1879f0a0906162e390531e9600c40c2808484674fb4119423b802e054c30487490eaa1a5426b8daf04c20a9c2ec85e10bc6060c3af96eb037508be3b5835724060a2a10ec08f01e908460f082531119080617b935083ff196414241e38af2194c0d1419b8b7e25143bf89fb0e3225cc4b4819a833b3fdc17f8ff282373f0417f8fc8822b45548b382bf1f25026e7c482b71f21026630581ff0a85016e1ac81150d6a30b2016c02d05da08647b0402d9eca01ec877400b83c63d54128811b0de6078c7aa8143201a4224016908d0016426437c86f70f56424484d9097108a07241be930b21060a441519086801700b40f18f552112050c806811b0016424420086fb0421002e005802d211a046c24b81e31eaa050482890890392420c2c0831b108a4c2c1608143201a1bcc84d80030b8606ac10e92f9212a353c1278fa501323f62016c1e31eaa05048288143201a03bc844802d2132120c160951e805b078c7aa8e09124a002c0a1900d02824144844807d01363e94016811b0df242441f9908b0006106419b927b0109002e0f18f5500b6017482890830016422208dc1e31eaa046c0a090508237078c7aa8143201a422408d82830401046e0f18f5502364234117908b0476424423984752132161438392dd212e388441a889b033a1bb433a855104e6090a141c11b211a08ec84881c9210616040f18f5500be08bc845807b063620f48f78e212606425a100c1e31eaa046c846823b21220724841858100be08bc845803300f62494704809b1f4a080420f90930aae0a0c9118473063621143d680848507046c846823b21220724841858103c63d5402f822f211601ec151819d05820c6c84c883d108247bc42d8e210d8a425c33a870d26750806100811b211a08ec84881c9210616040f18f5500be08bc845803300f60a8c0ce82c10636426441e884123de216c28883308403078c7aa822f211601ec019922308e6080208dc1e31eaa08bc84589251c1201f40018143201a422404d8fa508320ae204dc0ef009224c4014809b0506046c70c42b983c63d54117908b00f6000c019834510a247bc19b41a383460c62128c2ed000508ee117859903c603d2117c1e31eaa050c9b9900c83c7023c0f14211a6ea425a100c32510aa0cda0cec47508ee067484c41e383c64234162800283c7000c10c82ad21161ecc84841a3909e0cf20cec2c120a105f61be878c8273012c08ec08d02dd046e15c8282822b1ae41ac410f817a055c3fe823a81d71c6c38c819b0ce100f63ae8115021e046c54a803d143e03ac523802715261d740b6810914ca040c1178257152e1d8c811411b8eba1e6c52b811b14ca00f450f80271526095c075836b148d00f60758a470eba007454b84d7007a05b453281390f36047452b4139803a2a5c0758a472b7e2a5201eca99007a1d72075c75d022a009c09c8a97152603ac54c8917143e062ca35822b12a228d209cc75d02da29940878ec50eb9043e54c80eb8272009e3ae80eb1532009c50f803d807a0452013c0eb15321d740b68a65021e009c540411b82da1d7208ac16d14c903ae3ae816d14ca1d740758a1f28722a5c26b88bd146a0cfc18e836703c6295c0be811514ae1d743b68a4705d601c42e08a8f0236044a0bec75d03c6295ca1c8a9709ae22f40be8a472b7e098454a9637127e17040c1954282fb1d740f18a5728722a5c18e81158316327a087c0eb142e2a62075c75d0eda22f451a833f04a203ac08a85d71fba2a0447c84b126fe17fca6c8a4705ee133c050810e822b1d7445e8a3504a20cfc3b681f3152e135c0d18a81114a21f441185d90f8256acb6382012bf6508c84d40eb8eba22f451a8177152e08141c58a80804f1d7427884d9033a28d41d58a1f04a203ac08a8779004e57ac17e80e306d104e601e8a1f06861d7454983a104ae5b8439184db120620844138a81116e1e7409c8a95042205f452381090bcd04e6204875d09e22a4c3a18139151e102c56785311c52176418882ab0cba0e5c30d8a3486230c444c289a51b820394b0e403d803a2a5c1a183a7152e388c45a8e150bb200f405093b881d72a5c0758a1f03462a041a1875d19165102075c3a10eba03ac1d5c4d9016e180c9cd40eb952e135c1a18a8101d621f420d841f0b1e227487743a195262a5c26b834328ae287c1d08a3503ca))) (q (ReplayFast.packedGroup 6 0x5363a9816b007a053462681c318ae1bd462a8195031d070e3a9816b017105363a9816b029a02e605c8e2c829b1d4c26c939b0bb200840b5803d18ae0d3c37a849318aa1df4000801d060a31440a68aed18a62d5c1558253095906a63a986f518aa1c8c20484d909e2038c9a48619258a0464626840b0641065601e834f0ea61dd4a9d8c52831f38b43a9418181424c0205cc181031e147c0ca8b570ea61d8c62a84f30e4a00f405b9333044210246cf96db0852306c3e68b1d017231320cac18f16ae1d4c3b68c510ec631543b48aed10be084473a81e104a622a405080ab03061fdc61f939b242a367c4ec92ad09f638d42469331017a08d40d081d8831f1d4c3b18c5528d625345768df1187d0606284875282ff058c2d985c682fb0bb416282191ef1058e00591d482c3058477582b11a65058617682ad1a6d0576103821682a30d3c0ae414f85d2116a0a3c2e3048503ae4b480ea825b0d1c68f412389fa1efa070c78f0c16139c6aa87ec818f07a40bf81ac81471b7c8ff86d2813f027c10c82ff21f9027e87782ad21e1011605181690ea604bc0468175013e054c0a784d70e562d9ca8685430f82208c02288a50375027e1ad838d05b20994a0e814f0e560d6c0a3812d024615c42e083a9018e058c16c85c10752041c9da8029013e039c29883ad01e9027e9da821305b217041d48265133252949ac80e1013e4b4c21b96c50352070c915409f89be027c209817f0c2a1c5c915895b014d027e0a888ad08ae027a0a7c1810e9104f612d80f4825f54740b781299a8e1d9c1138570823b106c653411587625b3a085c10b0892074407381150432074c8904115a29e43fc7e580031ff2024c0e58f9721a61f5c031822326d5042e1ca8219058a451a06bc42f0641017602e93cf1279029e33680cb0c110216018808480cf019c053916b056e45c2053c2ef057a458a033d159228e0b1c8a7400b80ce002c06b913280cf019c08585590aae002c06b855d0ab616dc2de811501fe09740f2912d014e039c28e4115823a0454033800b01ae156c2db85bd0b76026c1e280af28d60e8c46f80150405045608a811d81ce364a08ac0d70016156c2de852301365adc3db410b8b7616f42a9406780ce002c06b85572259019e2db85bb00ce005c3c14067823a002c06b855d0ab6155c2ac85b70b7a16ec001825d223a03fc15d81cb224e4384143864d225e0a7c224820100ce1e9c05340ffa23a01ec7b8408383d61f0a01fc2012b4d002e2ae80d703a6156c01f8003010607242ab85bd0a8203fc0858f8f1cb21f7441b800a821701ec07fc09b229e3dec8668e5903fa1f5c435893d22a211247f98e410afe45543f580fe8137026c7bd82dd2285026e03d82bb1f09002e005839a8107074c2ad85bd0059019e100818e8017020c00582e305b215642ab8217023a16f406b8067083e178462a816b04f615642ab821711ce3152041c5bb0b7a16dc00582e3000215642ab8217023a035c2ae878d082a45ec77e91050bc220fc1c98d7f1e3d002e06b85590b6e16ec00580170ea2005c0be917e8017157406b8003023a16f40e9855b0aae1564005813d013617842f2810b0212020a085cbd1003a2b4a041c14f04f20afc7a0400b8016035c08e85bd03a6155c2dd8067083e1794041844901c60dc2041c0e902da0424175895f00aa04bc0b082f5162d002e08e81c903a6035c2ab85bd0b76042c005806783a60652005c5230a4e15642ab801703ca1b9c00e84150ab6107c2f285db001604547e7801b214d002e2ac8557002e07943d393870aba156c005864d0252000c2bf85230a8205cc04187d710d6019c3c8867720ee5adc04d4129a1aa0a7c06a82008017002c0b980830fae43042a0857f0f2219dc881410b81ae155c2de85230252074c085813da2c60afc7c7410ba14e5adc0859075027a3e3a094c5bb023a082410682eb02d6107420f85e118aa04a43f382f32d8d04a62f285e1082a04a424b8b34841b16f42dd84ba841316f42dd816d097507963b19386832b01ec7c7411d8b6e16f42dd80f081af16f42dd85b701ae03c617a8cd881af15742ad855701ae03c421b96eb0142047468d81658bc606ea08ec55701e2156c12e40f181ae16f407885bb02ca1e5c08e85e30cb22c346c980a102d6135c1958a89032a311c9aa969a832b16ec0b285bd01e205b43cb411d8b7616f4078816501ae156c2ab8195023a2c320cac0f10f2e05b40788c4704ae086487941658b7a0bd208ecd911b25035e06b85bd0b7605b42a940d78b7a03c42ae855b0aae035c00b801318aa1e8c2ee84372dd64e3c1a080a11632132c4f096e081af16f4078855d0ab6155c2ac85bb04ba08a408e820d04ba13c4655801d270e1e9c3b1831d160a082417d80d706de00b40ca94791042022c2d382f508da059208ec5570ab609742de80f10aba16ec32c820d04ae09545828d7f1b26007407180e716ea079412381c90239083617a8c468413039c01641298c8e04a20fbca67022e2fb20e0c6b1199d016602c808482cb330c6f08a88829f40ec13c9164829b367c0fb4145863a572a04dc09b22ca3e4415f915282531794126411da25a3dcc1789120807f000cb6c803f1ef5026e04d914905923e0204dc2f10135016e02d89da81fb17a40b280fc820304048ab82ed1f05040610c807b1f29) (q (ReplayFast.packedGroup 6 0x13943318253031a09d4873403f8e1e05ea017c00b0b8d0096009803f005e00946f1816e805f00fc01781d103a6002c0128081020a18240378045065e039c28781ef04a2252c051406f8026031c0b7832f049100fe017808f03a6002c0828013002e171c2c1806f0f0600fc0b2808901320394348406f80160414017808f0b8e160c296816301c100960178105004a01bc00581d3011e171c0b1852d0b0600fc070c125097500fe08280170f060114072803f0d220382092c105167e55cc092406f805e009403781050016074c047817e80df00bc01281050026005c0a78783024a0d7400581d3011e4c340b1957300dd059601781050016074c04785c702c60aa20a7c167008900960828025029e08b4022414f808a009401781d300160744072803f05a607940a786872dd9053e0f781e525c203ec01d406f859a09ac2d840258e0616bc01781d3001600940d6800d06a20b340a7826b012a022c07280e71b1d00360828017001a1e22012c02f03a61c0c0e8870900de00940b281050c12004c00b8251030206dc2ee81950c7906de082860904a200bc0e9870303a21c240378025002e06dc14681e104ae20240fe8504836f00bc0e881d30e061c24037802502ca04143048251030206dc1048daf01f6040c14e869c841300bc0e881d30e061c240378025020a182412880130c9a12f43b5816e836f041430481958bc607ec68d4181a142413a0b2c1050c12004c00b86df0ede18fc0ca81b70ee609443b581fd0ec900960828609002e0d543b7863f0bc612a401240a38f760822037c105002601bc903829d0475025e937829d0fbe15f2017c045020a18240098017005e025c051804b04a2060410681650a09083601780970146012c082860904a2060410680132ba21d94101837d0e120dec0918663126a13942f18daf01f6115c14d817b0d16091a091c32b0e3e098409195ba841b004c0b2857683030414009801703fa060431e832f23ae397c06680e30915060600980170bba041430485e30302346a0feca012589028e01780a30a1a0b7c0b3870305a204440c889330412025c16681d50306097c0fe4209820a182400986d30cc61e7c2a14191820a18240098017032217720fec10309ae0a9a0b3c1050459028e01780970026028c0b2c0710ed604d4901876b05d2378c0a689e8814700bc04b81050c12004c0f7820306fa07f40f7946302ca028a0adc0131036056c0ab958f09c202f430b85168147135c082860900260944051820909da1e7c0b3854284131d948ff8662840704149018120812f0414304801306ea0d4c1ab835106ee07bc04b81fd83fa1fb4273878f0fe6087ca0141fd820a18240098165070107be08286090026005c2ee824f032314143cf87d082cb060c0ea4097820a0642017c10503d600bc1a9835706a20ddc0b281d50306025c0c8d4630241059600980170a42177204bc1050c12004c1c080e0805f07ac08286090026005c00581d502ca07f4aab802f03160cb40c88d9d12660e14044932b051e1d3c10181ef081e11448c680e307124cc421b8f5f012e194c24d42038bb2174c010938c805f05940f581fd2aae002c101832f005e10ec23c853905861764010931a805f07ac101832f02ca075401782cb0612013c0bd420382ca07ac0ea81fd001652dc0a6817b002636cc96641fd820a005c3c1822c82cb0594082823a82cb005c3a48013007a07ac0ea818b020a18240b2810503d607540c580171c2a346c45480a1233a07f413e8ad1133202f4096875483fb36bc0f596ee81c3004c07041eb85c60df40f2c105024107860828609002e0a3412987d083870d841384195820a182431f82530f1d063e08280170691059e55e89b506961e3a0a7c6cb2c5904be009803c820b05a40228167020a0b9c0ca85470386170415a832d1bb21e0490188ed0ce225a41808619137e1c4c14d899501f654343e088bb0f9a004c43183792b1e1b7cab3873a820b06542a381c30bb2059c2e0804505d21e0419584d7025e04143898687076e22a4459919d06e656ec0c7410582ce17043c089690ce2070c2c58105012a157c0a7418f8026198c3c594030da504160b386c9020a059c00988630d5e04bc2a384d70b821e04338861905d221b449b833b2542060c051854f157a063c3c584330d1906560e185d9002e07840f2819502ce0b840e185c113861e0411c867107ba1c6a0f2c1e102ce0b842e080170a4e07946a441e9802e06560ca8c5483cb059c3c0875283c30784009832d02dd07860b383870ea5070e0b395230f0201120b3c12f0e8e004c0b3803c83530b8c79585d9028d059e0d480450a8e004c0b3827303861f1c3b89403022e1f343e992c5115623044188e150c0a37220ecc61f0c3a273a0e1cd550ea906a600b8749008a054c16b832d04ca004c6df81a90a2600f20d4c12f0e8d054e00b8751002e054c970874882eb0c7c1a1836d26e2208c25192e882d30d9c022412983b2188406840a5881213d40b8408d8026218c4d6404582de004e0b480130e8e011404687551b6e02943ca408d8a8e0cac009808d02ea230c3d0836d0ea5004e00981290c1106566d781030d0504163c085c105d219c433986350c5a167a027c7df020a013c02482f8831f198c4c98764829b07540ed804f296d02e63a9816b007a05340d480b918ad) (ReplayFast.packedGroup 6 0x449a061c0c3058a086487640c3a1ee0aec87740078186001a0aac25d000d054e8f98006829f0704003414b8336001a0a3c35f000d04e64ba8006825f4e04003412b8512001a092c189000d048e2dc8006824321fc003411582aa001a087c43d000d04162438006820727ec00340e1938e001a06ccc1b000d03363d38006819315cc00340c7a162001a05fc68f000d02de4a28006816b0ce400340b18e3a001a057c79b000d02b67628006814f38d400340a39b12001a04cce2d000d025e7148006811b37ec003408ba53a001a044c4ef000d021e278800681071db4003408189e6001a03fc763000d01be3bf800680cf1da400340618a16001a02bc509000d013e28380068097136400340458432446a020cf9b0ca63e5201fc16d000d00ee0b58006804b0eec1fd401980323d1c7a94019828605048054017a06a04fc8344013a6c6001a006d217000f0064022803b000e04140098017001a177436980cd2b461b1a006c0450032012c1a9800d0076001c00b80250cd214143b7942704c2068413b4025808a00640258353001a00ec00395c50cc6048c3b240198e96151c097800d0076001c0f981050c12006400681050c1256ec3df88b70101006634f80610cc50036012801900e2001c00687b50076004c00b85dd18aa19a44a08728804b04bc012801900e200fc4a08794807f001c00680190f6a01c4b614025803201c4003800d0f6a00ec3418fd10d19006601d8152801b00ec0828017001a00941758018804b00ec006801703d606c2006c00d020a1824009807110c604d402280250ed6015a01dc045007e013c0038105002e00ec85582d704ca0d449fa87830dfa393201dc04f007607bc0338041007604143048013002e1f343e988ab1182251c363862b2946145a033c04f007607bc00381050c1209440a380410076001c0828609002617640c785e102b61b9201fc03f000e0ccc006818b13660b8c9f6808a80af41ec32d8424809f1ec40208007001a041400b89b305c6039c6a686232771010601f803b000e0ccc0068017016e46ec0c593b9060601144d982e306fe022c6a693ed025620b4a0f81ef2a8657cc9de403f815e001a01dc007008a0b8c0a540258ed601c40464007801a041430480250bb2005c41f80cb0c32001c09c894d0026094425e85e300ad009601d8105002e00943c18007002605bc2668120804b00940038013007e05ba012c0250082013c00380d501d204140098017027205bc1a982030bd60dec30795792ad2367c25980970475013e08280170082276413e80250076008400380b500ce01141a9832d009e02c406a824b2692113c9e1807f0b46023c0dc81ec809f1864073804e808300940208067800e05a408281e9009608ea020c0070076003408286090196186402780b100420354009816f0082039c1a9832d273610dc25988b900e6123485685a10ad249ba027c013002e4c04050816f1a36012c2ee824f009d009601d8007001a04143048013002e1494012804b0196186412880672602028468d805680cf041401d8013000e00941a9801700de0034304852501961864172804b04a212f419680e701b202b400681050c12032c32080210752023c04385a10b4608fc08a81d700ce064c1e39501094901be00681050c12005c29280cb0c3200ec0038025009604143048013002e0fa412881031b5e015e2ee804fa58a141201fc35306fa080a012c017020a14940b4800d0c12004c62a86d10d761e242d5857b09a6444401291848077001c0068105002e190c4a68525014d001e3a58013008a001c0dd8017007e1f0c366804f01f6040c01d866a807f041430481bb008a001c0068013002e151c73a818305ea00fc04781dd05c6057a01fc1050c12178cadf8daf01f600ec34a4007808a06ec08286090026005c01f87ed0fa2178c02b84e70652041430485e3000d015e00b87d106ae1dac9018d2d0a8500fe11781050706182201dc1050c120d2c0c68e7504be060c10d40258ca2484a006c105004a003411d4025808a003401281c5039607242c481050c12004c19682330076052c9058057030a252c0d480a112b900ee01281c5002600340e4832d04660414304825120b6002c0128589038a0cb40e4803f053209a404a926f007603ec0828609001a094400980170a8e36bc2ec85e3107e19349fb853f097900fe01d80fb0d0e4b842a3403b804a0714009800d03920cb411981cb0016005c10d803b053a00fc96c404f820a005c3e180831b5d003601281c50392005c0278265001a42ac196845d053203ec343870925c21f0c0648017009e00340828025038a117407d826503920cb414c868725c206bc3e8860900de0a3459587a3215653dc4718d8726e64c5c22a406f802e00940d7804f001a04140e2845d01f609940e4832d05321a1c97087d1002617741a590ab29ee1624a008351036a002c21c81a10ace238410781df0db64fd44d38111262e361c30c810f133100360278013001a0222027c045004a005c02781c90361013e1a88025035e162400584390396072408286090026005c0f287030ed601bc2ee86690a0a06443e88323017e04440938b190b520b3c184804e80df004c01e81e50ed61c2401281af0e9600940e281050c1201bc11588bb0103528c3a3406f8026206c01281c9020a18241c081730bbe)))) (q (q (ReplayFast.packedGroup 6 0x4d743918217046e0cd42ea81d5159e01ec074801b0bf24ec4098817a80f74f949d88e0524ed01ae2c18079005e00749ae84e900d6085c11b833502a61754047807b009e0c2c14b8e050bf24fac1fe407b842e227414a815309d200ec0bd83fd009e21c40a481a480d7007401d806b03a215740e2819f029a05fa035c01d26ba160c03c802f007200ec0468109205205ec7af92cd005a28448138f3d07e607fc03540398b0601e4017801d26ba0fe407382b3007101e62e2800480e74674410950f18ad01be04186312aa901ae7b68143204900c603780310b7e138a018c03105c201bc92385bf01d6040a018c06f006216fc923806b0ac20092035c0b7007601bc923813902ee01ec9534031810e00ec03792470b7e02fc035803101ce04f2018c06f02ee00c405b861900e601ec03c8ce3007a10cc666407980de00c403d8073016e186492385d9007e01e40ba803d0866313203cc03f09ae315c4cb807300f200f203dc06f0b7e5864923846302424b3c1d6821c80f301bc2df81170226052c1738bd280e701bc05b8619248e176401f8177182630540ba8bea80d705dc0379247016e53e46e592a70de2157c0584063881e0252023c08900c10116043844a8087106c938403981fa2c12018c5fd1ba1000e00180311cb21f64042402d9c1a0d3412b81f0804f196c482400f8b0201ac0d14007863a4dc2002c00f000e011c00280e701c1003e003802701d20004026918b26b2477406380a70a4e058408a800f0856021c1e280d6804f038c01380790012112401d803f000e021c06a8441020a00b4025809701c2176400a8001099254241e18171021a11ac1038055003e17dc17681b3017202cc1a08653006f1fc466d402d807600fc00384210eb60ee4ad980cb01e203e40388038804f038c00380d10ab6009a015c3430fe1009e1d2800701a2156c064809701320d9433085830b9e005c04a808100ce02b405190ba802f4c046e04007804e00ac003801701ca074c7f540078056005c003821905da00dc04d802d1e72161c3d48449005e3dfc01d80f900e200fc329803981da00f201bc2190056005c07281d31fd100ae00b80f50056086415680e51fe900ae07a801701ca067200bc017004f001c04d80f50b0e00bc07f870f0201005e00b802b004e074c8704027802e009c0158039002e00ac073803703a644c403d8fba8073001c0b187030dfe0744383829d208a09bc09f89c1008a120c830402b804e005c0b3809f00fa04fc0b581cd000600ac17f80390fd641ca015c037229a493407387e30056046a01cc01702d607340018037013e088c03182ff22ea15fc07381ab02361f8c90d8f96804f005c01b80bd0086009c0b3809f00e600e43f580ef0052024404982ff04c645d2049c04302ce01cc0778029012200dc8a68575027500e605e8017004e027c01b8039229a49340b587e301ce073490d811b2832000a01cc0bd002e009c01b809f04460bfc839816b01ce073408d8003012600e40608f96802f02f400b80a5004f009c02180fb000e161c2d381d103a600bc044800b01f201c408381092a7e493c295814904ce540408a8489012a0c4c0b786af114253a435f810b02f20a64265809d037a0c5c47840a5802e010c1568219006e018c04f82230076039c7e18093018a493c01e87b920d21fa408b81a6802f0ab410c8037014a059c04f80170fd64574073857f263e3f0a052c219004e00dc2d381d3204a437c09f905f01ce120c7dc912300f715fc98f4037806e01ec0528219055a433c0e990c4814b01ec86682ff21a2074c863407b814a433403d8f5a814b08641768f58806f00dc05282ad0432071c0e5911e814b00dc0e581c702d501f681982ff208100de07a81c901fd001e079800702da026c013c1d30089001e00382ed0432039c695809b004e01f497f87d51e99009e0798587078e009c02580a502a9001e01b80e7018602d400381230272034a003c88f016a039c04d80e31be6021c04c8155014e11c400381f4818703cc04d8587004e429cb5b92ff00a900de0b680c3006e3f1415d8fc082db03cc0b6817301d2009c2d3403781e605b40b980e9039600da0b9c0f301ca026c01387a8806f03cc0748173219a3fcc0c0803702f9060611180630c8e074400181fb114634448a7866122a105ce079817302fb07440014173807203cc32381fb1f2e15543ed87dd100620dc12c839b044a107c330810a81e7021c003817d010e001c01d803f00c2138c33986710996176430c863501a600f40b9839901e6338c18e86e081e7132c18f80f31236484c3438bd305ce1c6a0b9c03f18aa26c462b40df96e64972013c02700de020c0c14027807605cc09185870b8216dc0c0818527ba070c17a802716fe304466f8ca90e3e081406f8b17179e07e41208094830b17040c1c12301a5060601f85c106c505ce0b9812311423f6c2e080d282e7048c384817282ff4b340bd417d80de05ce04180d385ea034a0b7c60d244a3542069c03b007e009c0698c5282db012c21b84350cce12e4030409b82fa026a0b4cd6d2d71059e0b482ad02cd05a60b482c5043245120b4c169229905ae88e82ff225505a615d916082cf0b5417f914282cb13fcb0e40eb8abe03aa0afc1db00a6077207fc0ff04320bb47b6415b80a220ea022c15b058a01120add11d0576) (q (ReplayFast.packedGroup 6 0x5e00680ad00270104008804106820c74000929512fa328a006c00100820d046538817179a003471e801310462c5400e819719b5004eb5f8040801b06fc02040018052000407c800d000202b400d85ff007600f400284dd0682124c66e4001801a006c2ec8005000201bc0098341006d00464888ccc80030004006801b0bb2004418e803b19924a5466d802b15610046000831d007e00ec0028031002200f2000c0170046003400d85d9007e00043c28033069a36bc66d40018046022400d86670001005e00280e51349000600d85d90042001407a9583000204da006c00d063a00ec00b400d8c8e00fc0028039008600bc0068ccd005a011c0478044808f54041208784808b003401c8043008200bc18e8ccd000a191c00d803f00661e14a878821233a01146098d870b9e0592022c005119e04b2016c00d007200bc666801b0abe0114351870b0059011600d85d900421c9c2358114801b0114017801b0e66010c027801b0be61c8c2ec8021000a0034214846b02ba0f0404784ff01a10036391804708d60032023c005140e0572022c02f00fe00740208b11029e1312017c0410072012c0238045003a2c4412b80ad005e0512022c04b008e3332021c03b007a04241a08039008633345e489c1003a5394588882104ae053c03f902280870d040028043015a2f445b387ef0946028406d80bd1331010e00283110035010601d803c807300ec01e83411192006a019c2e70059006e00d8029807e02e200dc31d000a05541cf804b0076006c0198725010202b401e950f007210241dd8acf005100e641180d9199900ce01d803d00660d0402584a31d665b1a019c0050076006c019831d100a253c06d4033863a00ec28d836d151e00be0a7882080370c7400bd2950079004e01d8a9280234a5400d4009805e002403a80c6801300bc0638009007604cc07b802f0022034402580e304fe032400b939a80130024002802f073e004c9cf935701ee00a62058147005100be0048005008600ec0028039000a004c9cf803f0012049401d804101a2156c2e285c3006635e400387848027004c02b80028027004c022802f08fe022403a80d10012156c0028591087200ec44384c914224b3c36e8062805f00bc00240458026001400480439af603a2009c0c701a200242ad80050b2210e411880750025010609a953901ee4e7a01cd2cd142100ce00280c9008a4d5c017c12b1421009e94a8b108027004408a400f811e0012001c00f01a200242ad8005002644cc8829169004e073c02f80028027050400c8009005e050400c814301a200242ad8005039200cc811903f202a017c0f18581002619640d14033a6e60022009d04d0026412a013c005226645ec0e481cf0026435cb6c805d22f9003e06880090ab63e547b58f8b004e003c002801900d211dc19e884f0629003e00280d10012156c7b58027001e3d740e4802fa6e63592007cf8b001e3e52009c6610025009e7ca8647008219647cc8013802613a40259224803341e4013906b013200e400c80d120e241ec072905d00ca3f5a00cc033004e41ac1fa907b003200cc013906b0086004c1fa8099005e056c7d1907f0caa0472021c033004e41ac1fa80990c8e00640288e05005e42047d186fb061a21ec4298087060e018420d883b20fd00ce0198099004e00e48354033855a41ea013c03320ba00140738fa300860fdc013907a808700cc072812e806741747a9803305e20e4407a80191406073c82b8e530aaa3e8c0718fd71116016201cc08700c237d42ad808b00a20062017c59901ea41e40179059013215d47a982af01c638147eb90810df61514a15887710d6390482e402f81ea0124043805300c2028c41d85f90212280c16c8e9d025100b6002808f0b8a00b200fca6d0232007a006c00d022a102c0a48530805b03d40af80d080470224051401f95ea31bc1508a6c803700f46268ccd199e275c01a8cca802b15940fb401182920c9a000c439073a0002005c34109260012004c3fd0135001e27480070cca004a003c01b00f200749ae800b0b06074c017800709d2022401d80ad011a00743919277077600443228c330baa02f4067888701c62b3c941800905b237940668317002a0444229801f00aa00b402181411e85005600a8a650732124c039401596e6037c410919d02ae00f2004c089030d001e056801b00f200749ae81c90016160c0e9802f000e0ff4008864525ee175400483ac802335f4980400789d2021c056808d077e112421f80e9000e191404a823704020bac066830f1ab5001e05084e9010e00ec056808d003a1c8c30c8535272e004400a92cd0092007c02a81b3000e0b641c784c900da196402d8cdd054a3142008c53509d2007429b80bb29d2008c1c740078366001c9628011063a08f2003c1b30732046401c8007023e06645774007800e239c6594039894613b44c7823c802306cc962823d100a128c4c7400989d21c8c00a8011009a0e3c4668009009e132200dc01b03a200e200dc58300f200bc035801b113a49da00dc07b0b0601e401784e900d600ec056801d26ba023430c800b03aa006c07480bd088601dc12288871bca042406681271ebe0c5c0d98399258a01ce03981568037038c444817b003606bc619401b80364b3c99c813080f713a42c18079005e01ac01d8089003a) (ReplayFast.packedGroup 4 0x762003c03f00060014037801718ad000e005803f18a2002c0018007007e00ec03880af00ce005409a8018800f002c01f80870006043c62a8041000200fc004400380160104000803f000e007462a80030013004c62b40038002002c01f8007003a3154020946b000631345ab8c3f0f962c72001c005077600340018d7301ca00240b48b488007003c0014007800e02b4005803f18aa131c000803f187d001e0058041000200fc0038c551892004e0a88c3e800f004c0058041000200fc00380211aaa59345f68c4115de2cac71e8b590f7e467445b81af12290086005803f0037125c6304007800200fc00b8af701ba1f144248c4b000a0eec0438001007e13542f28b2b01562d7c06a8411089a001c20384270049005e02089790009004e01f800b18a50036002865f07761f843718d791ae64d5c293820a8017003402083410002002c4d0882f12fa1aac5828823032e2f02005c00b015a00046558041063a543c41187c10682002c006826d11ce205c41580a101f602b40008b1917a2062c0f3400b80260034020801b002e002a00dc04100260d04002800d0036124c0008cac803700740208341015209b458d400b808200040058cc4802f02a46714013802e00340208341063a4a54009801d004202a400d40218002328a00dc26d1649))) (q (ReplayFast.packedGroup 2 0x4a541a08005000601bc6678cad0246375440b8ce31636065c5e94007800a000c037803f000e002400d803f00820024b268007189900260038005000600c40378041000200fc01d8c47131631bc62e84d5069e0464b7193e9003e4b145d787cd0fa6007419988ab118231548e688311c2a37245ae854b0cee) (q (ReplayFast.packedGroup 1 0xd040018001252a002400e8123004e375465140098082001cb5f800906820c74002800300de208c0ac8035002e0042004c041000e0004b5f8823063a) (ReplayFast.packedGroup 0 0x1040038005000600c4037831d00024a54670801719950006003831d0082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38213 : (runProg 6 (evenMask 217) (s38213,get4 s38213 0) p38213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h42 h44 h64 h72 h76 h80 h84 h88 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38213 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3546,(R Z7166 u64 64),(R u1 Z3 1)⟩,⟨Z1114,Z4698,Z1114,Z1114⟩,⟨(R Z1868 u108 108),Z5671,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2775,Z6288,Z2775,Z2775⟩⟩,⟨⟨Z141,Z3810,(R Z7396 u64 64),Z141⟩,⟨Z1335,(R (R Z5278 u42 42) u106 106),Z1335,Z1335⟩,⟨Z2233,(R (R Z5769 u42 42) u106 106),Z2233,Z2233⟩,⟨(R u113 Z2933 113),(R Z6486 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4330,(R (R Z7663 u88 88) u104 104),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1489 93),Z5471,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,Z5867,Z2435,Z2435⟩,⟨Z3082,Z6654,Z3082,Z3082⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4527 u42 42) u106 106),Z7833,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5570 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),Z6096,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3308,Z6845,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3614,(R Z7235 u88 88),(R u65 Z27 65)⟩,⟨Z1151,Z5216,Z1151,Z1151⟩,⟨Z1945,Z5698,Z1945,Z1945⟩,⟨Z2809,Z6382,Z2809,Z2809⟩⟩,⟨⟨Z247,Z3857,(R Z7520 u28 28),Z247⟩,⟨Z1359,Z5301,Z1359,Z1359⟩,⟨(R u44 (R Z2263 u42 42) 44),Z5788,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z2990,(R Z6522 u28 28),Z2990,Z2990⟩⟩,⟨⟨Z531,Z4370,(R Z7692 u28 28),Z531⟩,⟨(R u29 Z1505 29),Z5496,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),Z5980,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6692,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z936,(R (R Z4563 u42 42) u106 106),Z936,Z936⟩,⟨Z1754,Z5592,Z1754,Z1754⟩,⟨(R Z2651 u20 20),Z6148,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3339,(R Z6921 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R Z7266 u104 104),(R u65 Z62 65)⟩,⟨Z1191,Z5234,Z1191,Z1191⟩,⟨(R u103 Z2016 103),Z5719,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2832 103),Z6414,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z321 u8 8),Z3885,(R (R Z7570 u88 88) u104 104),(R Z321 u8 8)⟩,⟨Z1396,Z5425,Z1396,Z1396⟩,⟨(R u109 Z2323 109),Z5814,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3017,Z6556,Z3017,Z3017⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4414,(R (R Z7731 u28 28) u64 64),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1556 29),Z5516,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2522,Z6016,Z2522,Z2522⟩,⟨Z3209,(R Z6756 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u84 Z1017 84),Z4599,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1799,(R (R Z5618 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u84 Z2672 84),(R Z6188 u88 88),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3452,(R Z6993 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3758,(R (R Z7345 u28 28) u104 104),(R u1 Z99 1)⟩,⟨(R u29 Z1255 29),Z5257,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5742,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2867,(R (R Z6451 u28 28) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4226 u42 42) u106 106),(R (R (R Z7635 u28 28) u88 88) u104 104),(R u72 Z380 72)⟩,⟨(R u84 Z1448 84),Z5448,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2382,(R (R Z5851 u42 42) u106 106),Z2382,Z2382⟩,⟨Z3043,Z6592,Z3043,Z3043⟩⟩,⟨⟨(R u80 Z756 80),Z4467,(R Z7770 u104 104),(R u80 Z756 80)⟩,⟨(R u93 Z1594 93),Z5542,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2554 113),(R Z6060 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3292,(R Z6819 u88 88),Z3292,Z3292⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4658 u42 42) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,Z5645,Z1830,Z1830⟩,⟨Z2748,Z6242,Z2748,Z2748⟩,⟨Z3498,(R Z7106 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3564,(R Z7180 u104 104),(R u1 Z8 1)⟩,⟨Z1128,Z4714,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5679,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2779,(R Z6354 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u72 Z174 72),Z3818,(R (R Z7501 u28 28) u88 88),(R u72 Z174 72)⟩,⟨Z1345,Z5282,Z1345,Z1345⟩,⟨(R Z2238 u108 108),(R (R Z5773 u42 42) u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2947,(R Z6494 u28 28),Z2947,Z2947⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4335,(R Z7674 u88 88),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1493 93),Z5476,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2477 80),Z5871,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3089,Z6662,Z3089,Z3089⟩⟩,⟨⟨(R Z907 u20 20),Z4538,Z7844,(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5575,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),Z6114,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3314,Z6853,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R Z7243 u28 28),(R u65 Z34 65)⟩,⟨Z1158,Z5220,Z1158,Z1158⟩,⟨Z1956,Z5702,Z1956,Z1956⟩,⟨Z2817,Z6390,Z2817,Z2817⟩⟩,⟨⟨(R u14 Z265 14),Z3873,Z7534,(R u14 Z265 14)⟩,⟨Z1380,Z5305,Z1380,Z1380⟩,⟨(R u45 Z2304 45),(R (R Z5799 u42 42) u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z2996 u106 106),(R (R Z6530 u28 28) u64 64),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z555,Z4383,(R (R Z7704 u28 28) u64 64),Z555⟩,⟨(R u29 Z1509 29),Z5500,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2509 113),(R Z5988 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6700 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z958 u20 20),Z4575,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1761,(R (R Z5601 u42 42) u106 106),Z1761,Z1761⟩,⟨Z2659,Z6156,Z2659,Z2659⟩,⟨Z3353,Z6950,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,Z7285,(R u65 Z66 65)⟩,⟨(R Z1196 u88 88),Z5241,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2022 103),Z5723,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2841,Z6426,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z329 72),Z4194,(R Z7585 u28 28),(R u72 Z329 72)⟩,⟨Z1406,Z5429,Z1406,Z1406⟩,⟨(R u109 Z2328 109),(R (R Z5839 u42 42) u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3028,Z6564,Z3028,Z3028⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4426,Z7738,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),Z5526,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2526 49),Z6024,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3235 u64 64),(R Z6767 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z1024 84),Z4608,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1818,(R (R Z5632 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2681,Z6194,Z2681,Z2681⟩,⟨Z3458,(R Z7010 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3764,Z7356,(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),Z5263,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2056 u8 8),Z5746,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2887 u104 104),(R Z6458 u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4242,(R (R Z7641 u28 28) u88 88),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u84 Z1457 84),Z5453,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2394 45),Z5855,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3047,(R Z6600 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4478,(R (R Z7775 u64 64) u104 104),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5549,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2558 113),Z6068,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3296,(R Z6826 u88 88),Z3296,Z3296⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4666 u42 42) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,Z5653,Z1834,Z1834⟩,⟨Z2754,(R Z6250 u28 28),Z2754,Z2754⟩,⟨Z3505,(R Z7118 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R Z7207 u104 104),(R u65 Z19 65)⟩,⟨(R Z1142 u88 88),Z4726,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5690 u42 42) u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2783,Z6362,Z2783,Z2783⟩⟩,⟨⟨Z194,Z3827,(R Z7506 u88 88),Z194⟩,⟨Z1349,(R (R Z5293 u42 42) u106 106),Z1349,Z1349⟩,⟨(R u44 Z2248 44),Z5780,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z2967 u42 42),(R (R Z6502 u28 28) u104 104),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨Z512,Z4346,(R (R Z7681 u64 64) u88 88),Z512⟩,⟨(R u93 Z1497 93),(R (R Z5488 u42 42) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2492 49),Z5954,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3099 u108 108),(R Z6672 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u84 Z923 84),Z4546,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1712,Z5580,Z1712,Z1712⟩,⟨(R u113 Z2615 113),(R Z6128 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3318,(R Z6860 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,Z7248,(R u1 Z38 1)⟩,⟨Z1165,Z5225,Z1165,Z1165⟩,⟨Z1969,Z5707,Z1969,Z1969⟩,⟨(R u103 Z2821 103),(R Z6398 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u72 Z277 72),Z3877,(R Z7543 u104 104),(R u72 Z277 72)⟩,⟨(R Z1384 u28 28),Z5309,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2315 109),Z5804,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3000,Z6536,Z3000,Z3000⟩⟩,⟨⟨(R Z559 u76 76),Z4388,(R (R Z7710 u28 28) u104 104),(R Z559 u76 76)⟩,⟨(R u93 Z1530 93),Z5504,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2513 113),Z5996,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3183,(R Z6710 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u84 Z968 84),Z4582,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1786 u39 39),Z5607,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u84 Z2664 84),(R Z6166 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3375,(R (R Z6971 u28 28) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R Z7308 u88 88),(R u65 Z70 65)⟩,⟨Z1203,Z5246,Z1203,Z1203⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5734 u42 42) u106 106),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2847,Z6434,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z334 72),Z4202,(R Z7606 u104 104),(R u72 Z334 72)⟩,⟨Z1410,Z5434,Z1410,Z1410⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5843 u42 42) u106 106),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3032,(R Z6572 u104 104),Z3032,Z3032⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4443 u42 42) u106 106),(R Z7744 u104 104),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1580 93),Z5530,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2530 49),Z6034,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3245,Z6775,Z3245,Z3245⟩⟩,⟨⟨(R u84 Z1031 84),Z4614,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1822,(R (R Z5636 u42 42) u106 106),Z1822,Z1822⟩,⟨(R u113 Z2713 113),Z6210,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3464,(R (R Z7015 u64 64) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3771,(R Z7369 u64 64),(R u65 Z117 65)⟩,⟨Z1304,Z5268,Z1304,Z1304⟩,⟨(R Z2133 u106 106),(R (R Z5754 u42 42) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6470 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z440 65),Z4250,(R Z7646 u88 88),(R u65 Z440 65)⟩,⟨(R u29 Z1473 29),Z5459,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5859,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3051,(R Z6612 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z830,Z4498,(R Z7803 u104 104),Z830⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5555,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2577 49),Z6080,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3300,(R (R Z6831 u28 28) u104 104),Z3300,Z3300⟩⟩,⟨⟨Z1091,(R (R Z4671 u42 42) u106 106),Z1091,Z1091⟩,⟨(R u44 Z1838 44),Z5659,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2764,Z6260,Z2764,Z2764⟩,⟨Z3527,(R (R Z7127 u28 28) u64 64),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R Z7228 u88 88),(R u65 Z23 65)⟩,⟨Z1146,Z5211,Z1146,Z1146⟩,⟨Z1937,Z5694,Z1937,Z1937⟩,⟨Z2787,(R Z6370 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z221 65),Z3845,(R Z7510 u88 88),(R u65 Z221 65)⟩,⟨Z1355,(R (R Z5297 u42 42) u106 106),Z1355,Z1355⟩,⟨(R u44 Z2259 44),Z5784,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2979,(R Z6514 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R u12 Z519 12),Z4355,(R (R Z7687 u64 64) u88 88),(R u12 Z519 12)⟩,⟨(R u29 Z1501 29),(R (R Z5492 u42 42) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2497 49),Z5962,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3103 u108 108),Z6682,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z927,Z4555,Z927,Z927⟩,⟨(R Z1736 u42 42),Z5584,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2628,Z6136,Z2628,Z2628⟩,⟨Z3325,(R Z6877 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R Z7256 u64 64),(R u1 Z42 1)⟩,⟨Z1172,Z5230,Z1172,Z1172⟩,⟨(R Z1974 u104 104),Z5713,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2828,(R Z6406 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z292,Z3881,Z7553,Z292⟩,⟨Z1392,Z5419,Z1392,Z1392⟩,⟨(R u109 Z2319 109),Z5809,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3009,Z6548,Z3009,Z3009⟩⟩,⟨⟨(R Z563 u76 76),Z4402,(R Z7723 u28 28),(R Z563 u76 76)⟩,⟨(R Z1552 u78 78),Z5508,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2517 113),Z6008,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3205,Z6738,Z3205,Z3205⟩⟩,⟨⟨Z979,(R (R Z4594 u42 42) u106 106),Z979,Z979⟩,⟨(R Z1791 u39 39),Z5613,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2668,Z6180,Z2668,Z2668⟩,⟨Z3388,(R Z6982 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R Z7331 u64 64),(R u1 Z89 1)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5252,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2042,Z5738,Z2042,Z2042⟩,⟨Z2856,Z6444,Z2856,Z2856⟩⟩,⟨⟨(R u103 Z342 103),Z4214,Z7625,(R u103 Z342 103)⟩,⟨(R u84 Z1441 84),Z5442,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2357 109),(R (R Z5847 u42 42) u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3037,Z6584,Z3037,Z3037⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4454,Z7754,(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),Z5536,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),Z6050,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3260,Z6808,Z3260,Z3260⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R Z4650 u42 42) u106 106),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u44 Z1826 44),Z5641,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2734,Z6220,Z2734,Z2734⟩,⟨Z3489,(R Z7083 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R (R Z7376 u64 64) u104 104),(R u65 Z127 65)⟩,⟨Z1327,Z5273,Z1327,Z1327⟩,⟨(R u44 Z2199 44),Z5758,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u49 Z2902 49),(R Z6478 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z455,Z4318,(R Z7655 u88 88),Z455⟩,⟨(R u93 Z1485 93),Z5464,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),Z5863,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u44 Z3060 44),(R Z6620 u104 104),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4511,(R Z7810 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1644 80),(R (R Z5566 u42 42) u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2587 49),Z6088,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3304,Z6839,Z3304,Z3304⟩⟩,⟨⟨Z1106,Z4687,Z1106,Z1106⟩,⟨Z1860,Z5667,Z1860,Z1860⟩,⟨Z2771,Z6274,Z2771,Z2771⟩,⟨Z3538,(R Z7147 u104 104),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,(R Z7169 u64 64),(R u1 Z4 1)⟩,⟨Z1117,Z4702,Z1117,Z1117⟩,⟨(R (R Z1869 u104 104) u108 108),Z5675,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2776,(R Z6292 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u12 Z150 12),Z3811,(R Z7489 u88 88),(R u12 Z150 12)⟩,⟨Z1336,Z5279,Z1336,Z1336⟩,⟨Z2235,(R (R Z5770 u42 42) u106 106),Z2235,Z2235⟩,⟨(R u113 Z2934 113),(R Z6488 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4331,(R (R Z7664 u88 88) u104 104),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1490 93),Z5472,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2440 44),Z5868,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3083,Z6656,Z3083,Z3083⟩⟩,⟨⟨Z883,Z4530,Z7835,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5571 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),(R Z6098 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3311,(R Z6847 u64 64),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R (R Z7237 u64 64) u88 88),(R u65 Z28 65)⟩,⟨Z1154,Z5217,Z1154,Z1154⟩,⟨Z1946,Z5699,Z1946,Z1946⟩,⟨(R Z2810 u39 39),Z6384,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u14 Z255 14),Z3861,(R (R Z7521 u28 28) u64 64),(R u14 Z255 14)⟩,⟨Z1360,Z5302,Z1360,Z1360⟩,⟨(R u45 Z2297 45),(R (R Z5796 u42 42) u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2993 u106 106),(R Z6524 u28 28),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z550,Z4374,(R Z7695 u28 28),Z550⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5497,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2506 113),(R Z5982 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6694,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z953,(R (R Z4564 u42 42) u106 106),Z953,Z953⟩,⟨Z1757,Z5593,Z1757,Z1757⟩,⟨(R Z2652 u20 20),Z6150,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3341,(R Z6931 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R Z7267 u104 104),(R u65 Z63 65)⟩,⟨Z1192,Z5235,Z1192,Z1192⟩,⟨(R u103 Z2019 103),Z5720,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2833 103),Z6416,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3886,(R (R Z7577 u64 64) u88 88),(R (R Z322 u8 8) u39 39)⟩,⟨Z1402,Z5426,Z1402,Z1402⟩,⟨(R u109 Z2324 109),Z5815,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3018,Z6558,Z3018,Z3018⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4415,(R Z7733 u104 104),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1557 29),Z5522,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2523 49),Z6018,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3211,Z6759,Z3211,Z3211⟩⟩,⟨⟨(R u84 Z1018 84),Z4602,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u103 Z1808 103),Z5620,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u84 Z2673 84),(R Z6190 u28 28),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3454,Z6995,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R (R Z7352 u28 28) u64 64),(R u1 Z100 1)⟩,⟨Z1278,Z5258,Z1278,Z1278⟩,⟨(R (R Z2053 u8 8) u39 39),Z5743,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2868,(R (R Z6452 u28 28) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4227 u42 42) u106 106),(R (R Z7638 u28 28) u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u84 Z1450 84),Z5449,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2383 45),(R (R Z5852 u42 42) u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3044,Z6594,Z3044,Z3044⟩⟩,⟨⟨(R u80 Z757 80),Z4470,(R Z7771 u104 104),(R u80 Z757 80)⟩,⟨(R u93 Z1595 93),(R (R Z5544 u42 42) u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2555 113),Z6062,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3293,(R Z6820 u88 88),Z3293,Z3293⟩⟩,⟨⟨Z1065,(R (R Z4659 u42 42) u106 106),Z1065,Z1065⟩,⟨Z1831,Z5646,Z1831,Z1831⟩,⟨Z2749,Z6244,Z2749,Z2749⟩,⟨Z3500,(R (R Z7107 u28 28) u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R Z7187 u64 64),(R u1 Z11 1)⟩,⟨Z1131,Z4715,Z1131,Z1131⟩,⟨(R u109 Z1905 109),(R (R Z5687 u42 42) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,(R Z6356 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3821,(R Z7502 u88 88),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1346,Z5283,Z1346,Z1346⟩,⟨(R Z2239 u108 108),Z5776,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2953,(R Z6496 u28 28),Z2953,Z2953⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4336,(R Z7675 u88 88),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1494 93),Z5477,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2482 u104 104) u108 108),Z5872,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3091,Z6664,Z3091,Z3091⟩⟩,⟨⟨(R u84 Z920 84),Z4541,Z7846,(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5577,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),Z6118,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3315,(R Z6855 u64 64),Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z35,Z3619,(R Z7244 u28 28),Z35⟩,⟨Z1160,Z5221,Z1160,Z1160⟩,⟨Z1957,Z5703,Z1957,Z1957⟩,⟨Z2818,Z6392,Z2818,Z2818⟩⟩,⟨⟨(R u14 Z267 14),Z3874,(R Z7540 u104 104),(R u14 Z267 14)⟩,⟨(R Z1381 u28 28),Z5306,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5800 u42 42) u106 106),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z2997 u106 106),(R (R Z6531 u28 28) u64 64),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z556,Z4384,(R (R Z7706 u28 28) u104 104),Z556⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5501,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2510 113),Z5990,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3158,Z6704,Z3158,Z3158⟩⟩,⟨⟨(R Z959 u20 20),Z4576,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1762 u106 106),Z5602,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u84 Z2661 84),Z6158,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3357,(R Z6951 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R Z7286 u64 64),(R u65 Z67 65)⟩,⟨(R Z1197 u88 88),Z5242,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5724,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2843,Z6428,Z2843,Z2843⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4195,(R (R Z7587 u28 28) u64 64),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1407,Z5430,Z1407,Z1407⟩,⟨Z2329,(R (R Z5840 u42 42) u106 106),Z2329,Z2329⟩,⟨Z3029,(R Z6566 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4430,(R Z7740 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),Z5527,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2527 49),(R Z6026 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3237,(R Z6768 u28 28),Z3237,Z3237⟩⟩,⟨⟨(R u84 Z1025 84),Z4609,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1819,(R (R Z5633 u42 42) u106 106),Z1819,Z1819⟩,⟨(R u49 Z2682 49),Z6198,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3460,(R Z7011 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,(R Z7361 u64 64),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),Z5264,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z5747,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2888 u88 88),(R Z6460 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u1 Z408 1),Z4243,(R (R (R Z7642 u28 28) u64 64) u88 88),(R u1 Z408 1)⟩,⟨(R Z1462 u76 76),Z5454,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2395 45),Z5856,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3048,(R Z6606 u104 104),Z3048,Z3048⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4486 u42 42) u106 106),Z7782,(R u80 (R u72 Z812 72) 80)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5550,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2574,(R Z6070 u104 104),Z2574,Z2574⟩,⟨Z3297,(R (R Z6828 u64 64) u88 88),Z3297,Z3297⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4667 u42 42) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1835 44),(R (R Z5656 u42 42) u106 106),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2757,(R Z6252 u28 28),Z2757,Z2757⟩,⟨Z3506,(R (R Z7120 u28 28) u104 104),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R Z7216 u28 28),(R u65 Z20 65)⟩,⟨(R Z1143 u88 88),Z4730,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1917 109),(R (R Z5691 u42 42) u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2784,Z6364,Z2784,Z2784⟩⟩,⟨⟨(R u1 Z195 1),Z3829,(R Z7507 u88 88),(R u1 Z195 1)⟩,⟨Z1350,(R (R Z5294 u42 42) u106 106),Z1350,Z1350⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5781,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R Z2970 u42 42),(R (R Z6504 u28 28) u104 104),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u12 Z513 12),Z4349,(R Z7682 u88 88),(R u12 Z513 12)⟩,⟨(R u93 Z1498 93),(R (R Z5489 u42 42) u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2493 49),Z5956,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3100,Z6674,Z3100,Z3100⟩⟩,⟨⟨(R u84 Z924 84),Z4547,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1733 u42 42),Z5581,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2616 113),Z6130,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3319,(R Z6861 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R Z7249 u104 104),(R u1 Z39 1)⟩,⟨Z1167,Z5226,Z1167,Z1167⟩,⟨(R Z1971 u104 104),Z5708,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2822,(R Z6400 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z285 72),Z3878,(R Z7544 u104 104),(R u72 Z285 72)⟩,⟨(R Z1385 u28 28),Z5310,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2316 109),Z5806,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3004,(R Z6538 u104 104),Z3004,Z3004⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4394 u42 42) u106 106),(R (R (R Z7711 u28 28) u64 64) u104 104),(R Z560 u76 76)⟩,⟨(R u93 Z1531 93),Z5505,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),(R Z5998 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3195,(R Z6712 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u84 Z969 84),Z4583,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1787 u39 39),Z5608,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2665,(R Z6168 u64 64),Z2665,Z2665⟩,⟨Z3382,(R Z6973 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R Z7309 u28 28),(R u65 Z71 65)⟩,⟨Z1205,Z5247,Z1205,Z1205⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5735 u42 42) u106 106),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2850,Z6438,Z2850,Z2850⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4203,(R Z7607 u104 104),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1411,(R (R Z5436 u42 42) u106 106),Z1411,Z1411⟩,⟨(R u45 Z2337 45),(R (R Z5844 u42 42) u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3033,Z6578,Z3033,Z3033⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4446,(R Z7745 u104 104),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1581 93),Z5531,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),Z6038,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3255,(R Z6778 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u84 Z1035 84),Z4618,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u44 Z1823 44),(R (R Z5637 u42 42) u106 106),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2714 113),Z6212,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3465,Z7029,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R Z7371 u104 104),(R u65 Z118 65)⟩,⟨Z1307,(R (R Z5270 u42 42) u106 106),Z1307,Z1307⟩,⟨Z2189,Z5755,Z2189,Z2189⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6472 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4251,(R Z7647 u88 88),(R u65 Z441 65)⟩,⟨(R u29 Z1477 29),Z5460,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2411 109),Z5860,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3052,(R Z6614 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4502,(R Z7804 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5556,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2578 49),Z6082,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3301,(R Z6834 u28 28),Z3301,Z3301⟩⟩,⟨⟨Z1095,Z4678,Z1095,Z1095⟩,⟨Z1847,Z5663,Z1847,Z1847⟩,⟨Z2768,(R Z6262 u104 104),Z2768,Z2768⟩,⟨Z3528,(R Z7129 u104 104),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R (R Z7230 u88 88) u104 104),(R u65 Z24 65)⟩,⟨(R Z1147 u88 88),Z5212,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1940,Z5695,Z1940,Z1940⟩,⟨Z2796,(R Z6372 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R (R Z7511 u64 64) u88 88),(R u65 Z226 65)⟩,⟨Z1356,Z5298,Z1356,Z1356⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5785,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z2983,(R Z6516 u28 28),Z2983,Z2983⟩⟩,⟨⟨(R u12 Z522 12),Z4358,(R Z7688 u28 28),(R u12 Z522 12)⟩,⟨(R u29 Z1502 29),(R (R Z5493 u42 42) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2500 49),Z5974,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3104 u108 108),(R Z6686 u64 64),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z928,Z4556,Z928,Z928⟩,⟨(R Z1737 u42 42),Z5585,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2645,(R Z6138 u104 104),Z2645,Z2645⟩,⟨Z3328,(R Z6880 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R Z7257 u104 104),(R u1 Z43 1)⟩,⟨Z1174,Z5231,Z1174,Z1174⟩,⟨Z1975,Z5714,Z1975,Z1975⟩,⟨(R u103 Z2829 103),(R Z6408 u28 28),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z298 u78 78),Z3882,Z7559,(R Z298 u78 78)⟩,⟨Z1393,Z5421,Z1393,Z1393⟩,⟨(R u109 Z2320 109),Z5810,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3011,Z6550,Z3011,Z3011⟩⟩,⟨⟨Z564,Z4406,(R Z7725 u28 28),Z564⟩,⟨Z1553,Z5512,Z1553,Z1553⟩,⟨(R u113 Z2518 113),Z6010,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3206,(R Z6752 u88 88),Z3206,Z3206⟩⟩,⟨⟨Z980,(R (R Z4595 u42 42) u106 106),Z980,Z980⟩,⟨(R u103 Z1796 103),Z5614,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u84 Z2669 84),Z6182,(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3433,(R (R Z6984 u28 28) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3739,(R (R Z7332 u28 28) u88 88),(R u1 Z90 1)⟩,⟨(R (R Z1226 u8 8) u20 20),Z5253,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2044,Z5739,Z2044,Z2044⟩,⟨Z2859,(R Z6446 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u103 Z344 103),Z4215,(R Z7626 u64 64),(R u103 Z344 103)⟩,⟨Z1443,Z5443,Z1443,Z1443⟩,⟨(R u109 Z2358 109),(R (R Z5848 u42 42) u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3038,Z6586,Z3038,Z3038⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4458,Z7755,(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1591 93),Z5537,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2551 113),(R Z6054 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3261,(R Z6810 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R (R Z4651 u42 42) u106 106),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u44 Z1827 44),Z5642,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2737,Z6228,Z2737,Z2737⟩,⟨Z3491,(R Z7087 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3795,(R Z7387 u64 64),(R u65 Z128 65)⟩,⟨(R Z1328 u28 28),Z5274,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2209,Z5759,Z2209,Z2209⟩,⟨(R u113 Z2921 113),(R Z6480 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,Z4322,(R Z7657 u88 88),Z459⟩,⟨(R u93 Z1486 93),(R (R Z5466 u42 42) u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5864,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u44 Z3066 44),(R Z6624 u104 104),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4514,(R (R Z7811 u64 64) u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1648 80),(R (R Z5567 u42 42) u106 106),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2588 49),Z6090,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3305,(R Z6840 u104 104),Z3305,Z3305⟩⟩,⟨⟨Z1107,Z4690,Z1107,Z1107⟩,⟨(R (R Z1865 u104 104) u108 108),Z5668,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2772,Z6278,Z2772,Z2772⟩,⟨Z3540,(R Z7148 u104 104),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3561,(R Z7176 u88 88),(R u1 Z6 1)⟩,⟨Z1119,Z4706,Z1119,Z1119⟩,⟨(R (R Z1870 u104 104) u108 108),Z5677,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2777,Z6350,Z2777,Z2777⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3813,(R Z7490 u28 28),(R (R Z164 u8 8) u20 20)⟩,⟨Z1341,Z5280,Z1341,Z1341⟩,⟨(R Z2236 u108 108),(R (R Z5771 u42 42) u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2942,(R (R Z6490 u64 64) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4332,(R (R (R Z7666 u64 64) u88 88) u104 104),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1491 93),(R (R Z5474 u42 42) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5869,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3085,Z6658,Z3085,Z3085⟩⟩,⟨⟨(R Z904 u20 20),Z4531,(R Z7836 u64 64),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5572,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),(R Z6100 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3312,(R Z6848 u104 104),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R Z7238 u28 28),(R u65 Z29 65)⟩,⟨Z1155,Z5218,Z1155,Z1155⟩,⟨Z1948,Z5700,Z1948,Z1948⟩,⟨Z2815,Z6386,Z2815,Z2815⟩⟩,⟨⟨(R u14 Z256 14),Z3866,(R Z7523 u104 104),(R u14 Z256 14)⟩,⟨Z1375,Z5303,Z1375,Z1375⟩,⟨(R u45 Z2300 45),(R (R Z5797 u42 42) u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2994,(R Z6526 u28 28),Z2994,Z2994⟩⟩,⟨⟨Z551,Z4378,(R (R Z7696 u28 28) u64 64),Z551⟩,⟨(R u29 Z1507 29),Z5498,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),(R Z5984 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6696,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z954,Z4570,Z954,Z954⟩,⟨(R Z1759 u106 106),Z5595,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2653 u20 20),Z6152,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3351,(R Z6947 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R (R Z7271 u64 64) u104 104),(R u65 Z64 65)⟩,⟨Z1193,Z5237,Z1193,Z1193⟩,⟨(R u103 Z2020 103),Z5721,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2835,(R Z6418 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3927,(R Z7578 u28 28),(R (R Z323 u8 8) u39 39)⟩,⟨Z1403,Z5427,Z1403,Z1403⟩,⟨(R u109 Z2325 109),Z5816,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3023,Z6560,Z3023,Z3023⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4418,Z7735,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1564 29),Z5523,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),Z6020,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3233 u64 64),Z6760,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u84 Z1019 84),Z4604,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u103 Z1809 103),Z5622,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u84 Z2674 84),(R Z6191 u28 28),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3455,(R Z7001 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3762,Z7353,(R u1 Z101 1)⟩,⟨(R u93 Z1281 93),(R (R Z5261 u42 42) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5744,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2871,(R Z6454 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4234,(R (R Z7639 u28 28) u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1452,Z5450,Z1452,Z1452⟩,⟨(R u45 Z2385 45),Z5853,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3045,Z6596,Z3045,Z3045⟩⟩,⟨⟨(R u80 Z758 80),Z4474,(R Z7773 u104 104),(R u80 Z758 80)⟩,⟨Z1604,Z5547,Z1604,Z1604⟩,⟨(R u113 Z2556 113),Z6064,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3294,(R (R Z6821 u88 88) u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4662 u42 42) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1832 44),Z5648,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2750,(R Z6246 u88 88),Z2750,Z2750⟩,⟨Z3501,(R (R Z7110 u88 88) u104 104),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3572,(R Z7203 u88 88),(R u1 Z14 1)⟩,⟨Z1140,Z4718,Z1140,Z1140⟩,⟨(R u109 Z1906 109),(R (R Z5688 u42 42) u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2781,(R Z6358 u28 28),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z180 72),Z3823,(R Z7503 u88 88),(R u72 Z180 72)⟩,⟨Z1347,Z5284,Z1347,Z1347⟩,⟨(R Z2240 u108 108),Z5777,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2959,(R Z6498 u28 28),Z2959,Z2959⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z4342 u42 42) u106 106),(R Z7678 u88 88),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1495 93),Z5478,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),(R Z5907 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3093,Z6668,Z3093,Z3093⟩⟩,⟨⟨(R u84 Z921 84),Z4542,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5578,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6122 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3316,(R Z6857 u104 104),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R Z7245 u28 28),(R u1 Z36 1)⟩,⟨Z1161,Z5223,Z1161,Z1161⟩,⟨Z1967,Z5704,Z1967,Z1967⟩,⟨(R u103 Z2819 103),Z6394,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z270 u8 8),Z3875,(R Z7541 u104 104),(R Z270 u8 8)⟩,⟨(R Z1382 u28 28),Z5307,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2313 109),(R (R Z5801 u42 42) u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2998 u106 106),(R (R Z6532 u28 28) u64 64),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z557,Z4386,(R (R Z7707 u28 28) u104 104),Z557⟩,⟨(R u93 Z1527 93),Z5502,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2511 113),Z5992,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3181 u64 64),(R Z6706 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z960 u20 20),Z4578,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1763 u106 106),Z5603,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2662,Z6162,Z2662,Z2662⟩,⟨Z3359,(R Z6958 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3679,(R Z7289 u64 64),(R u65 Z68 65)⟩,⟨(R Z1198 u88 88),Z5243,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5732 u42 42) u106 106),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2844,Z6430,Z2844,Z2844⟩⟩,⟨⟨(R u72 Z332 72),Z4198,(R Z7589 u104 104),(R u72 Z332 72)⟩,⟨Z1408,Z5431,Z1408,Z1408⟩,⟨(R u45 Z2331 45),(R (R Z5841 u42 42) u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3030,(R Z6568 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4434,(R Z7742 u104 104),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1568 29),Z5528,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2528 49),(R Z6028 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3242,Z6769,Z3242,Z3242⟩⟩,⟨⟨(R u84 Z1029 84),Z4610,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u44 Z1820 44),(R (R Z5634 u42 42) u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2694 49),Z6200,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3462,(R Z7012 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R Z7362 u104 104),(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),Z5265,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z5749,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6462 u88 88) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z414 1),Z4246,(R Z7643 u88 88),(R u1 Z414 1)⟩,⟨(R u29 Z1468 29),(R (R Z5457 u42 42) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2398 45),Z5857,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3049,(R Z6608 u104 104),Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4487 u42 42) u106 106),Z7789,(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5552 u42 42) u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2575,(R Z6072 u104 104),Z2575,Z2575⟩,⟨Z3298,(R Z6829 u28 28),Z3298,Z3298⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4669 u42 42) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1836 44),Z5657,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2762,Z6254,Z2762,Z2762⟩,⟨Z3521,(R Z7124 u28 28),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7226 u64 64),(R u65 Z21 65)⟩,⟨(R Z1144 u88 88),Z5208,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,(R (R Z5692 u42 42) u106 106),Z1924,Z1924⟩,⟨Z2785,Z6366,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R Z7508 u88 88),(R u1 Z200 1)⟩,⟨Z1353,(R (R Z5295 u42 42) u106 106),Z1353,Z1353⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5782,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2973,(R Z6510 u28 28),Z2973,Z2973⟩⟩,⟨⟨(R u12 Z517 12),Z4350,(R (R Z7684 u64 64) u88 88),(R u12 Z517 12)⟩,⟨(R u93 Z1499 93),(R (R Z5490 u42 42) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2494 49),Z5958,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3101 u108 108),Z6676,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u84 Z925 84),Z4550,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1734 u42 42),Z5582,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2617 113),Z6132,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3320,(R (R Z6862 u64 64) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,Z7251,(R u1 Z40 1)⟩,⟨Z1169,(R (R Z5228 u42 42) u106 106),Z1169,Z1169⟩,⟨(R Z1972 u104 104),(R (R Z5710 u42 42) u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2823 103),(R Z6402 u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u72 Z286 72),Z3879,(R (R Z7545 u64 64) u104 104),(R u72 Z286 72)⟩,⟨Z1386,Z5311,Z1386,Z1386⟩,⟨(R u109 Z2317 109),Z5807,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3005,(R Z6540 u104 104),Z3005,Z3005⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4395 u42 42) u106 106),(R Z7718 u28 28),(R Z561 u76 76)⟩,⟨(R u93 Z1533 93),Z5506,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2515 113),(R Z6000 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3197,Z6714,Z3197,Z3197⟩⟩,⟨⟨(R u84 Z970 84),Z4586,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1788 u39 39),(R (R Z5610 u42 42) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2666,Z6171,Z2666,Z2666⟩,⟨Z3384,(R (R Z6974 u88 88) u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z87,Z3726,(R Z7312 u104 104),Z87⟩,⟨Z1210,Z5248,Z1210,Z1210⟩,⟨(R u103 Z2029 103),(R (R Z5736 u42 42) u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2852,Z6440,Z2852,Z2852⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4206,(R Z7608 u104 104),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1412,Z5438,Z1412,Z1412⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5845 u42 42) u106 106),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3034,Z6580,Z3034,Z3034⟩⟩,⟨⟨Z724,Z4449,(R Z7746 u104 104),Z724⟩,⟨(R u93 Z1582 93),Z5533,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2532 49),Z6046,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3258,(R Z6794 u88 88),Z3258,Z3258⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z4619,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1824,Z5638,Z1824,Z1824⟩,⟨(R u113 Z2719 113),Z6214,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3467,(R Z7057 u28 28),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3774,(R Z7372 u104 104),(R u65 Z125 65)⟩,⟨Z1316,Z5271,Z1316,Z1316⟩,⟨(R u44 Z2197 44),Z5756,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2893,(R Z6474 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z446 65),Z4314,(R Z7649 u88 88),(R u65 Z446 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5461,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5861,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3054,(R Z6616 u104 104),Z3054,Z3054⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4506,(R Z7806 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1638 80),Z5557,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2579 49),Z6084,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3302,(R Z6835 u28 28),Z3302,Z3302⟩⟩,⟨⟨Z1096,Z4682,Z1096,Z1096⟩,⟨Z1848,(R (R Z5665 u42 42) u106 106),Z1848,Z1848⟩,⟨Z2769,Z6270,Z2769,Z2769⟩,⟨Z3531,Z7131,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R Z7232 u88 88),(R u65 Z25 65)⟩,⟨Z1148,Z5213,Z1148,Z1148⟩,⟨Z1941,Z5696,Z1941,Z1941⟩,⟨Z2802,Z6378,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R (R Z7514 u28 28) u104 104),(R u65 Z232 65)⟩,⟨Z1357,Z5299,Z1357,Z1357⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5786,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z2985,(R Z6518 u28 28),Z2985,Z2985⟩⟩,⟨⟨Z524,Z4362,(R (R Z7689 u28 28) u104 104),Z524⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5494,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2502 49),Z5976,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3105,(R Z6688 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z929,(R (R Z4561 u42 42) u106 106),Z929,Z929⟩,⟨Z1750,Z5586,Z1750,Z1750⟩,⟨Z2649,(R Z6140 u104 104),Z2649,Z2649⟩,⟨Z3335,Z6901,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,Z7259,(R u1 Z44 1)⟩,⟨Z1186,Z5232,Z1186,Z1186⟩,⟨(R Z1976 u104 104),Z5716,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2830 103),Z6410,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z300,Z3883,(R Z7560 u64 64),Z300⟩,⟨Z1394,Z5422,Z1394,Z1394⟩,⟨(R u109 Z2321 109),Z5811,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3012,Z6552,Z3012,Z3012⟩⟩,⟨⟨(R u12 Z567 12),Z4408,(R (R Z7726 u28 28) u64 64),(R u12 Z567 12)⟩,⟨(R u29 Z1554 29),(R (R Z5514 u42 42) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2519 113),Z6012,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3207,(R Z6753 u28 28),Z3207,Z3207⟩⟩,⟨⟨Z981,(R (R Z4596 u42 42) u106 106),Z981,Z981⟩,⟨(R u103 Z1797 103),Z5615,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u84 Z2670 84),Z6184,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3434,(R Z6987 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3741,(R (R Z7342 u64 64) u88 88),(R u1 Z91 1)⟩,⟨(R (R Z1227 u8 8) u20 20),Z5255,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2047,Z5740,Z2047,Z2047⟩,⟨(R Z2862 u64 64),(R Z6448 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u103 Z345 103),Z4218,(R Z7629 u64 64),(R u103 Z345 103)⟩,⟨(R u84 Z1444 84),Z5445,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2363 109),(R (R Z5849 u42 42) u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3041,Z6588,Z3041,Z3041⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4462,Z7757,(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1592 93),Z5539,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2552 113),(R Z6056 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3263,(R Z6817 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R (R Z4654 u42 42) u106 106),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1828,Z5643,Z1828,Z1828⟩,⟨Z2742,(R Z6232 u64 64),Z2742,Z2742⟩,⟨Z3495,(R Z7096 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,Z7390,(R u65 Z129 65)⟩,⟨(R Z1329 u28 28),Z5275,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2230,Z5760,Z2230,Z2230⟩,⟨(R u113 Z2927 113),(R Z6482 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4323,(R (R Z7661 u88 88) u104 104),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1487 93),Z5469,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5865,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3079,(R (R Z6626 u64 64) u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4518,(R (R Z7814 u64 64) u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1651 80),(R (R Z5568 u42 42) u106 106),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2589 49),Z6092,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3306,Z6842,Z3306,Z3306⟩⟩,⟨⟨Z1108,Z4694,Z1108,Z1108⟩,⟨(R (R Z1866 u104 104) u108 108),Z5669,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2773,Z6280,Z2773,Z2773⟩,⟨Z3542,(R (R Z7151 u64 64) u104 104),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3563,(R Z7177 u28 28),(R u1 Z7 1)⟩,⟨Z1120,Z4710,Z1120,Z1120⟩,⟨Z1871,Z5678,Z1871,Z1871⟩,⟨Z2778,Z6352,Z2778,Z2778⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3816,(R Z7493 u104 104),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1344,Z5281,Z1344,Z1344⟩,⟨(R Z2237 u108 108),(R (R Z5772 u42 42) u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2946,(R (R Z6492 u64 64) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4334,(R Z7673 u88 88),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1492 93),Z5475,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2471 80),Z5870,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3087,Z6660,Z3087,Z3087⟩⟩,⟨⟨(R Z906 u20 20),Z4534,Z7837,(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5574,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),Z6106,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3313,Z6850,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,(R (R Z7240 u28 28) u104 104),(R u65 Z31 65)⟩,⟨Z1156,Z5219,Z1156,Z1156⟩,⟨Z1949,Z5701,Z1949,Z1949⟩,⟨(R u103 Z2816 103),Z6388,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u14 Z264 14),Z3868,(R Z7531 u104 104),(R u14 Z264 14)⟩,⟨Z1376,Z5304,Z1376,Z1376⟩,⟨(R u45 Z2303 45),(R (R Z5798 u42 42) u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2995 u106 106),(R Z6528 u28 28),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z554,Z4382,(R (R Z7697 u28 28) u104 104),Z554⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5499,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2508 113),(R Z5986 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6698 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z957 u20 20),Z4574,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1760 u106 106),Z5598,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2654 u20 20),Z6154,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3352,(R Z6948 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,Z7279,(R u65 Z65 65)⟩,⟨(R Z1195 u88 88),(R (R Z5240 u42 42) u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2021 103),Z5722,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2840,(R Z6420 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z328 72),Z3963,(R (R Z7580 u28 28) u104 104),(R u72 Z328 72)⟩,⟨Z1405,Z5428,Z1405,Z1405⟩,⟨(R u109 Z2326 109),(R (R Z5838 u42 42) u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3026,Z6562,Z3026,Z3026⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4422,Z7736,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z5525 u42 42) u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),Z6022,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3234 u64 64),(R Z6763 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z1023 84),Z4606,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1815,Z5624,Z1815,Z1815⟩,⟨Z2675,(R Z6192 u28 28),Z2675,Z2675⟩,⟨Z3456,Z7004,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3763,(R Z7354 u104 104),(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),Z5262,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5745,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2877,(R Z6456 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4238,(R (R Z7640 u28 28) u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u84 Z1454 84),Z5452,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2386 45),Z5854,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3046,(R Z6598 u64 64),Z3046,Z3046⟩⟩,⟨⟨Z776,Z4475,(R Z7774 u104 104),Z776⟩,⟨Z1606,Z5548,Z1606,Z1606⟩,⟨(R u113 Z2557 113),Z6066,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3295,(R Z6823 u88 88),Z3295,Z3295⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4663 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1833 44),Z5652,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2752,(R Z6248 u88 88),Z2752,Z2752⟩,⟨Z3503,(R (R Z7117 u64 64) u88 88),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R Z7204 u28 28),(R u1 Z18 1)⟩,⟨Z1141,Z4722,Z1141,Z1141⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5689 u42 42) u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2782,(R Z6360 u28 28),Z2782,Z2782⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3825,(R (R Z7504 u88 88) u104 104),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1348,(R (R Z5292 u42 42) u106 106),Z1348,Z1348⟩,⟨Z2241,Z5779,Z2241,Z2241⟩,⟨Z2964,(R Z6500 u28 28),Z2964,Z2964⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z4343 u42 42) u106 106),(R Z7680 u88 88),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1496 93),Z5480,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2491 49),Z5935,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3096,(R Z6670 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u84 Z922 84),Z4543,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5579,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),(R Z6124 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3317,(R Z6858 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R (R Z7247 u28 28) u64 64),(R u1 Z37 1)⟩,⟨Z1164,Z5224,Z1164,Z1164⟩,⟨Z1968,Z5706,Z1968,Z1968⟩,⟨Z2820,Z6396,Z2820,Z2820⟩⟩,⟨⟨(R u72 Z276 72),Z3876,(R Z7542 u104 104),(R u72 Z276 72)⟩,⟨(R Z1383 u28 28),Z5308,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2314 109),Z5802,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,Z6534,Z2999,Z2999⟩⟩,⟨⟨Z558,Z4387,(R (R Z7708 u28 28) u104 104),Z558⟩,⟨(R u93 Z1528 93),Z5503,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2512 113),Z5994,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3182 u64 64),(R Z6708 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u84 Z967 84),Z4580,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1765,Z5605,Z1765,Z1765⟩,⟨(R u84 Z2663 84),Z6164,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3372,(R Z6960 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,Z7307,(R u65 Z69 65)⟩,⟨(R Z1199 u88 88),Z5245,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5733 u42 42) u106 106),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2846,Z6432,Z2846,Z2846⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4199,Z7591,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1409,Z5433,Z1409,Z1409⟩,⟨(R u45 Z2332 45),(R (R Z5842 u42 42) u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3031,(R Z6570 u104 104),Z3031,Z3031⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4442 u42 42) u106 106),(R Z7743 u104 104),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1569 29),Z5529,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2529 49),Z6030,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3243,(R Z6771 u104 104),Z3243,Z3243⟩⟩,⟨⟨(R u84 Z1030 84),Z4611,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1821,(R (R Z5635 u42 42) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2708 113),(R Z6202 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3463,(R Z7014 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3769,Z7364,(R u65 Z116 65)⟩,⟨(R u93 Z1299 93),Z5267,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),Z5751,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z6464 u88 88) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),Z4247,(R (R Z7644 u88 88) u104 104),(R u65 Z434 65)⟩,⟨(R u29 Z1469 29),Z5458,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2409 109),Z5858,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3050,(R Z6610 u104 104),Z3050,Z3050⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4494,(R Z7790 u64 64),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5554,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),Z6078,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3299,(R Z6830 u28 28),Z3299,Z3299⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z4670 u42 42) u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1837,Z5658,Z1837,Z1837⟩,⟨Z2763,Z6258,Z2763,Z2763⟩,⟨Z3522,(R Z7126 u28 28),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R (R Z7227 u28 28) u88 88),(R u65 Z22 65)⟩,⟨(R Z1145 u88 88),Z5209,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1936,Z5693,Z1936,Z1936⟩,⟨Z2786,Z6368,Z2786,Z2786⟩⟩,⟨⟨(R u1 Z206 1),Z3842,(R Z7509 u88 88),(R u1 Z206 1)⟩,⟨Z1354,(R (R Z5296 u42 42) u106 106),Z1354,Z1354⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5783,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z2976,(R Z6512 u28 28),Z2976,Z2976⟩⟩,⟨⟨(R u12 Z518 12),Z4354,(R (R Z7686 u64 64) u88 88),(R u12 Z518 12)⟩,⟨Z1500,(R (R Z5491 u42 42) u106 106),Z1500,Z1500⟩,⟨(R u49 Z2495 49),Z5960,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3102 u108 108),Z6680,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z926,Z4554,Z926,Z926⟩,⟨Z1735,Z5583,Z1735,Z1735⟩,⟨Z2626,Z6134,Z2626,Z2626⟩,⟨Z3321,Z6876,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,Z7252,(R u1 Z41 1)⟩,⟨Z1170,Z5229,Z1170,Z1170⟩,⟨(R Z1973 u104 104),Z5712,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u103 Z2827 103),(R Z6404 u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u72 Z289 72),Z3880,Z7552,(R u72 Z289 72)⟩,⟨Z1390,Z5312,Z1390,Z1390⟩,⟨(R u109 Z2318 109),Z5808,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3006,Z6546,Z3006,Z3006⟩⟩,⟨⟨(R Z562 u76 76),Z4398,(R Z7719 u28 28),(R Z562 u76 76)⟩,⟨(R u93 Z1535 93),Z5507,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2516 113),Z6006,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3201,Z6715,Z3201,Z3201⟩⟩,⟨⟨(R u84 Z971 84),Z4587,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1789,Z5612,Z1789,Z1789⟩,⟨(R u84 Z2667 84),Z6178,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3385,(R (R Z6981 u64 64) u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R Z7319 u64 64),Z88⟩,⟨Z1216,(R (R Z5251 u42 42) u106 106),Z1216,Z1216⟩,⟨Z2041,(R (R Z5737 u42 42) u106 106),Z2041,Z2041⟩,⟨Z2853,Z6442,Z2853,Z2853⟩⟩,⟨⟨(R u103 Z341 103),Z4210,(R (R Z7611 u64 64) u104 104),(R u103 Z341 103)⟩,⟨Z1440,Z5441,Z1440,Z1440⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5846 u42 42) u106 106),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3035,Z6582,Z3035,Z3035⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4450,(R (R Z7747 u64 64) u104 104),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5535 u42 42) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2549 113),Z6048,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3259,(R Z6798 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z4649 u42 42) u106 106),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1825,Z5640,Z1825,Z1825⟩,⟨Z2731,Z6218,Z2731,Z2731⟩,⟨Z3488,(R Z7067 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R Z7374 u104 104),(R u65 Z126 65)⟩,⟨Z1317,Z5272,Z1317,Z1317⟩,⟨(R u44 Z2198 44),Z5757,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u49 Z2895 49),(R Z6476 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4316,(R (R Z7652 u88 88) u104 104),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),Z5463,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2420 109),Z5862,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u44 Z3055 44),(R Z6618 u104 104),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4510,(R Z7808 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1642 80),Z5558,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2586 49),Z6086,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3303,(R (R Z6838 u28 28) u64 64),Z3303,Z3303⟩⟩,⟨⟨Z1101,Z4686,Z1101,Z1101⟩,⟨Z1854,Z5666,Z1854,Z1854⟩,⟨Z2770,Z6272,Z2770,Z2770⟩,⟨Z3536,(R Z7146 u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R Z7233 u88 88),(R u65 Z26 65)⟩,⟨Z1149,(R (R Z5215 u42 42) u106 106),Z1149,Z1149⟩,⟨Z1943,Z5697,Z1943,Z1943⟩,⟨Z2805,Z6380,Z2805,Z2805⟩⟩,⟨⟨Z244,Z3855,(R Z7517 u28 28),Z244⟩,⟨Z1358,Z5300,Z1358,Z1358⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5787,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z2987,(R Z6520 u28 28),Z2987,Z2987⟩⟩,⟨⟨Z530,Z4366,(R Z7691 u28 28),Z530⟩,⟨(R u29 Z1504 29),Z5495,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2504 49),Z5978,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6690,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z934,(R (R Z4562 u42 42) u106 106),Z934,Z934⟩,⟨Z1751,Z5587,Z1751,Z1751⟩,⟨(R Z2650 u20 20),Z6146,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3337,Z6907,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R Z7264 u64 64),(R u1 Z45 1)⟩,⟨Z1187,Z5233,Z1187,Z1187⟩,⟨(R u103 Z2015 103),(R (R Z5718 u42 42) u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2831,Z6412,Z2831,Z2831⟩⟩,⟨⟨Z314,Z3884,(R (R Z7567 u28 28) u88 88),Z314⟩,⟨Z1395,(R (R Z5424 u42 42) u106 106),Z1395,Z1395⟩,⟨(R u109 Z2322 109),Z5813,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3016,Z6554,Z3016,Z3016⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4410,(R (R Z7729 u28 28) u64 64),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1555 29),Z5515,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2521 113),Z6014,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3208,Z6754,Z3208,Z3208⟩⟩,⟨⟨Z988,Z4598,Z988,Z988⟩,⟨(R u103 Z1798 103),Z5616,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2671,(R Z6186 u88 88),Z2671,Z2671⟩,⟨Z3451,(R (R Z6991 u28 28) u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R Z7343 u28 28),(R u1 Z92 1)⟩,⟨Z1254,Z5256,Z1254,Z1254⟩,⟨(R Z2051 u39 39),Z5741,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2864 u64 64),(R (R Z6450 u28 28) u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u103 Z346 103),Z4219,(R (R Z7633 u28 28) u88 88),(R u103 Z346 103)⟩,⟨Z1446,(R (R Z5447 u42 42) u106 106),Z1446,Z1446⟩,⟨(R (R Z2381 u78 78) u106 106),(R (R Z5850 u42 42) u106 106),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3042,Z6590,Z3042,Z3042⟩⟩,⟨⟨(R u80 Z755 80),Z4466,Z7761,(R u80 Z755 80)⟩,⟨(R u93 Z1593 93),Z5541,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),(R Z6058 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3291,(R (R Z6818 u28 28) u88 88),Z3291,Z3291⟩⟩,⟨⟨Z1042,(R (R Z4655 u42 42) u106 106),Z1042,Z1042⟩,⟨(R u44 Z1829 44),Z5644,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2743,Z6238,Z2743,Z2743⟩,⟨Z3496,(R Z7099 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R Z7391 u64 64),(R u65 Z130 65)⟩,⟨(R Z1330 u28 28),Z5276,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2231,(R (R Z5768 u42 42) u106 106),Z2231,Z2231⟩,⟨(R u113 Z2928 113),(R Z6484 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z465 14),Z4326,(R (R Z7662 u88 88) u104 104),(R u14 Z465 14)⟩,⟨(R u93 Z1488 93),Z5470,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2424 109),Z5866,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3080,(R (R Z6628 u64 64) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4526 u42 42) u106 106),(R (R Z7816 u64 64) u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u88 88),(R (R Z5569 u42 42) u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2590 49),Z6094,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3307,Z6844,Z3307,Z3307⟩⟩,⟨⟨Z1111,Z4697,Z1111,Z1111⟩,⟨(R Z1867 u104 104),Z5670,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2774,Z6282,Z2774,Z2774⟩,⟨Z3545,Z7165,Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38213 ok38213)
