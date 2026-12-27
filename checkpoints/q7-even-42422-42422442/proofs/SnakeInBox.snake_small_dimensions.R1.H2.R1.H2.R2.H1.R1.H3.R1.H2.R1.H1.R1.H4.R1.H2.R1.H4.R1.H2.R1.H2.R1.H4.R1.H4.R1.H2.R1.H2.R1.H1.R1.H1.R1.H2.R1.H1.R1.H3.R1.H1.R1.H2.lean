import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s36911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023841345) (lf 107761266884616) (lf 57349)) (node (lf 1351717) (lf 107213926793256) (lf 9076626837863919976486) (lf 1351717)) (node (lf 1135012671898681516) (lf 6420241643651337650206) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 843811) (lf 16912449614) (lf 843811) (lf 843811))) (node (node (lf 7305658333200028598407) (lf 3162407) (lf 828740400520232974) (lf 7305658333200028598407)) (node (lf 33538393350157) (lf 116553870327875) (lf 9076689898154307928120) (lf 33538393350157)) (node (lf 1035945575395639430) (lf 1008905279020367912) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621353597059760168) (lf 698140415144149006) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1140973581) (lf 3424597) (lf 108861583835156) (lf 1140973581)) (node (lf 91880723694654925561987088) (lf 7527046280379342618640) (lf 9445831973799331790956) (lf 91880723694654925561987088)) (node (lf 48933972254741) (lf 112161729380396) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192058031) (lf 972868789379727398) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 188425) (lf 107212047613968) (lf 9076843001849941131286) (lf 188425)) (node (lf 105015642742935) (lf 864786790262095900) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 116560312827956) (lf 2056413) (lf 2056413)) (node (lf 69826975260759) (lf 76974940848136) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1204363) (lf 141304224686273) (lf 7231790286609372577804) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 783720904101576748) (lf 8781695105466144456742) (lf 88858040197222780681601030)) (node (lf 12819226783) (lf 7527091324072197799966) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 138553498501216) (lf 1990819) (lf 1990819))) (node (node (lf 13624500363) (lf 3178801) (lf 140747018862606) (lf 13624500363)) (node (lf 1062952877763674252) (lf 14362894422) (lf 9076897063737167347768) (lf 1062952877763674252)) (node (lf 127557845942408) (lf 1008918473160097832) (lf 127557845942408) (lf 127557845942408)) (node (lf 9224444023324234301610) (lf 747682760227078164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 3195235) (lf 9003083046053221351444) (lf 1543675923)) (node (lf 64324987412517) (lf 8855301925681393827856) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406036) (lf 98967723868206) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926084186217) (lf 138004682096688) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10330573028832359645192) (lf 1144003925214478352) (lf 828752495148138532) (lf 10330573028832359645192)) (node (lf 3825639465) (lf 1008906378532012060) (lf 3825639465) (lf 3825639465)) (node (lf 6510321693) (lf 117659958689846) (lf 6510321693) (lf 6510321693)) (node (lf 9372058511608756486326) (lf 6124994647185017716744) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 9463472261) (lf 3326211) (lf 101164465455116) (lf 9463472261)) (node (lf 57727112241189) (lf 954870335063883822) (lf 13288128560) (lf 57727112241189)) (node (lf 140750441922744) (lf 8855392005370522796062) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443613413) (lf 738675560167014408) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552868493) (lf 3440955) (lf 6789140490831622602772) (lf 112711552868493)) (node (lf 131403384971431) (lf 17046986878) (lf 140750776959046) (lf 131403384971431)) (node (lf 100344827939107644646129676) (lf 1080981565829988392) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127639725) (lf 10403102742) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801187861) (lf 3309935) (lf 8781397859094644441110) (lf 46732801187861)) (node (lf 134702591025301) (lf 774706000279355420) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653084887) (lf 9371864819434403758126) (lf 135804653084887) (lf 135804653084887)) (node (lf 140753663525096) (lf 1071964473856475204) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 855771350710796430) (lf 13086867484) (lf 108862657576996) (lf 855771350710796430)) (node (lf 1564861) (lf 123151745400860) (lf 1564861) (lf 1564861)) (node (lf 6510338127) (lf 9371909865326282195008) (lf 6510338127) (lf 6510338127)) (node (lf 114852675792889672121417788) (lf 8707601867903835865096) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1543626759) (lf 3244303) (lf 6124994650483552600078) (lf 1543626759)) (node (lf 57728185999369) (lf 954870336271843392) (lf 1062977062656868400) (lf 57728185999369)) (node (lf 15369609413) (lf 1008900880973791272) (lf 15369609413) (lf 15369609413)) (node (lf 6912794663) (lf 698140415009931276) (lf 6912794663) (lf 6912794663))) (node (node (lf 81605370723245044590043142) (lf 3211591) (lf 972858889278455828) (lf 81605370723245044590043142)) (node (lf 35737416622121) (lf 8264852992934283558928) (lf 130857722298476) (lf 35737416622121)) (node (lf 12322920488879339946054) (lf 8264952087519248678956) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9298226494919463764140) (lf 11006861348) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615985488019) (lf 3375485) (lf 107762206408726) (lf 100615985488019)) (node (lf 65424633159703) (lf 123151745089564) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288981) (lf 123156980039726) (lf 6510288981) (lf 6510288981)) (node (lf 13724936101522781667380) (lf 15973179502) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 794653) (lf 878296495940796446) (lf 9445777891021384646692) (lf 794653)) (node (lf 1548349) (lf 16107044892) (lf 1548349) (lf 1548349)) (node (lf 6510321753) (lf 8855446073854818779212) (lf 6510321753) (lf 6510321753)) (node (lf 115457138711704186634747966) (lf 828737101985349640) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 90119) (lf 70926889525345) (lf 129751499767816) (lf 90119)) (node (lf 88255274414891845003001860) (lf 112163272884264) (lf 9076689888258703278118) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 8855211861385427648542) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 131955623329876) (lf 1925349) (lf 1925349))) (node (node (lf 9740061023700435124228) (lf 3309863) (lf 1044913185855242254) (lf 9740061023700435124228)) (node (lf 90673421238059478307651620) (lf 138546787237955) (lf 130854232637496) (lf 90673421238059478307651620)) (node (lf 15638143175) (lf 1008906378532012072) (lf 15638143175) (lf 15638143175)) (node (lf 16175145189) (lf 828747553117241358) (lf 16175145189) (lf 16175145189))) (node (node (lf 1140957193) (lf 3490135) (lf 130851816718356) (lf 1140957193)) (node (lf 91882494649641645356941328) (lf 7084333429808762830864) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 102762974726248130400632852) (lf 116559775957036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788374758) (lf 1071947981182058534) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5972877321) (lf 774698305241579536) (lf 9076897045045469675542) (lf 5972877321)) (node (lf 9076653869361651925142) (lf 1008901980485435420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 131953475846196) (lf 2056415) (lf 2056415)) (node (lf 13798700558169410289718) (lf 78074452492296) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1597587) (lf 1157564759124345024) (lf 7231862344203410636812) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 918841537910636588) (lf 9003083055948826001446) (lf 88859811120685952352403462)) (node (lf 35738222010417) (lf 864777995108745246) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852597349) (lf 139654083887216) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143932939) (lf 3326257) (lf 9003083042754686468110) (lf 42333143932939)) (node (lf 26941189349415) (lf 15033983072) (lf 130855037943876) (lf 26941189349415)) (node (lf 5302214667) (lf 117653516173352) (lf 5302214667) (lf 5302214667)) (node (lf 68726792478765) (lf 10403086356) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161191059) (lf 3211625) (lf 6125057705276382412822) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 9298077826646756917264) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 100067235512366) (lf 1761367) (lf 1761367)) (node (lf 13577380161132323242088) (lf 16845832248) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 221203) (lf 13086556188) (lf 1062939679261065252) (lf 221203)) (node (lf 105565532897460) (lf 105558351282204) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369933) (lf 138550679928886) (lf 8389369933) (lf 8389369933)) (node (lf 1007731) (lf 82472499068936) (lf 1007731) (lf 1007731)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 9445615748240659480588) (lf 10000375941)) (node (lf 31338833174537) (lf 1135002771931029550) (lf 14496235568) (lf 31338833174537)) (node (lf 614467) (lf 123155906297886) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 85221278351368) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828891648401546) (lf 3350935) (lf 8781388850795878055956) (lf 918828891648401546)) (node (lf 131403384938639) (lf 711647907975233552) (lf 9445840960107865620550) (lf 131403384938639)) (node (lf 130306960629957) (lf 1144037459110920232) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823917) (lf 1071941933532561430) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 116558232961156) (lf 3457393) (lf 10066722838) (lf 116558232961156)) (node (lf 9002857885867424759956) (lf 1008893184392282140) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164759) (lf 1080959575597367342) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662547) (lf 16845946950) (lf 16443662547) (lf 16443662547))) (node (node (lf 8191210140077751713934) (lf 123158389325852) (lf 127554355527716) (lf 8191210140077751713934)) (node (lf 2056381) (lf 139646433083420) (lf 2056381) (lf 2056381)) (node (lf 8523604055) (lf 9371954901322555981888) (lf 8523604055) (lf 8523604055)) (node (lf 141304224653501) (lf 9445471630853560107016) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4764917767) (lf 3391773) (lf 7969669057857863204878) (lf 4764917767)) (node (lf 90068884478223274941366282) (lf 12886237248) (lf 1153051255569743920) (lf 90068884478223274941366282)) (node (lf 125908377247941) (lf 1144008871808172072) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 828747552983023628) (lf 15638257831) (lf 15638257831))) (node (node (lf 96216999387271) (lf 3375437) (lf 1098959680723877908) (lf 96216999387271)) (node (lf 62126769446959) (lf 864770297587630096) (lf 134156391448686) (lf 62126769446959)) (node (lf 5704933395) (lf 8264961094718503436332) (lf 5704933395) (lf 5704933395)) (node (lf 62129856929839) (lf 1130531060825522212) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118208171532423) (lf 3473789) (lf 8781541974282720559126) (lf 118208171532423)) (node (lf 93696104703966975552176150) (lf 139646432772124) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272277) (lf 139649654702126) (lf 15101272277) (lf 15101272277)) (node (lf 139104664576181) (lf 16510050422) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 532497) (lf 954870333990141982) (lf 11140464678) (lf 532497)) (node (lf 4094074925) (lf 17046683676) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942040) (lf 131955086458956) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304358953199) (lf 1044909887320358920) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1138821) (lf 14167680482238421401664) (lf 140746616209416) (lf 1138821)) (node (lf 125905692565637) (lf 123158389325864) (lf 130853024677926) (lf 125905692565637)) (node (lf 8523341855) (lf 783713201815928862) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 131955757547606) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3391789) (lf 9002839848374808018958) (lf 1006739467)) (node (lf 130303739125901) (lf 1080980466318344259) (lf 8560262128882793775160) (lf 130303739125901)) (node (lf 14564237449) (lf 918839882200645672) (lf 14564237449) (lf 14564237449)) (node (lf 7315742795) (lf 16845488142) (lf 7315742795) (lf 7315742795))) (node (node (lf 79724190736521) (lf 3473755) (lf 8707836061681529323540) (lf 79724190736521)) (node (lf 12282405043) (lf 95667175669776) (lf 12282405043) (lf 12282405043)) (node (lf 134705007239381) (lf 8855446056262632734764) (lf 134705007239381) (lf 134705007239381)) (node (lf 1144046262788341934) (lf 138001057775664) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 729109) (lf 878307490117713936) (lf 91270471270436) (lf 729109)) (node (lf 1515577) (lf 1144009971319816220) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 7896071254737473241142) (lf 1728667) (lf 1728667)) (node (lf 140204310323415) (lf 666607514862911496) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1409359877) (lf 1157563658807279808) (lf 747674507178983436) (lf 1409359877)) (node (lf 819750800901554310) (lf 1080958479508570156) (lf 12348489776) (lf 819750800901554310)) (node (lf 8657575985) (lf 7896125284738862252062) (lf 8657575985) (lf 8657575985)) (node (lf 7315693605) (lf 90170356359204) (lf 7315693605) (lf 7315693605))) (node (node (lf 42333143932933) (lf 3424567) (lf 6789077440436839301140) (lf 42333143932933)) (node (lf 61026049777679) (lf 16107462768) (lf 9445795923012080205892) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 138546787237928) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129722466349) (lf 1071941933398343700) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7748434236364146507923) (lf 3342697) (lf 7969732112650693017622) (lf 7748434236364146507923)) (node (lf 134702591025331) (lf 116557896908816) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426781003847) (lf 8855301942174068244526) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303419363565) (lf 1130534360702631992) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1269899) (lf 107214061027356) (lf 1153011673150652452) (lf 1269899)) (node (lf 12886417588) (lf 1080969471201902620) (lf 12886417588) (lf 12886417588)) (node (lf 15101305037) (lf 1080969471202017344) (lf 15101305037) (lf 15101305037)) (node (lf 2056435) (lf 9002686722688942260232) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221666949) (lf 3178761) (lf 129751768203276) (lf 13221666949)) (node (lf 26940786647049) (lf 12080930868) (lf 16375513136) (lf 26940786647049)) (node (lf 1663171) (lf 9372026940224896368670) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 882790748243132424) (lf 7986815079) (lf 7986815079))) (node (node (lf 25840603766799) (lf 3547567) (lf 91269397528596) (lf 25840603766799)) (node (lf 1071952929991475342) (lf 810727101253779472) (lf 134154915053656) (lf 1071952929991475342)) (node (lf 990904631520952460) (lf 16912449576) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127590605) (lf 90170355744804) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 116560313360516) (lf 3309941) (lf 1107967979624464406) (lf 116560313360516)) (node (lf 1499191) (lf 94560953106460) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 8855392014166615818286) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056519836713138) (lf 1107994370387132486) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6509813789) (lf 548892) (lf 135250937036836) (lf 6509813789)) (node (lf 2056383) (lf 14227767324) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 138551351017536) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345000124) (lf 91268592222216) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208302727) (lf 3359007) (lf 9076473702282449567758) (lf 11208302727)) (node (lf 11745452171) (lf 1144021520621748288) (lf 1153056753127964720) (lf 11745452171)) (node (lf 56630687948871) (lf 963865983540641832) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781959) (lf 16845471756) (lf 16577781959) (lf 16577781959))) (node (node (lf 6420178585566483398790) (lf 3359055) (lf 7969822183543728963604) (lf 6420178585566483398790)) (node (lf 62125695672361) (lf 963849490866176016) (lf 140753863966836) (lf 62125695672361)) (node (lf 16309199059) (lf 8265006130714777223212) (lf 16309199059) (lf 16309199059)) (node (lf 69826438324303) (lf 1107975678689460260) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 963857191810515078) (lf 3383707) (lf 130851950936086) (lf 963857191810515078)) (node (lf 135802102669491) (lf 963864884028997660) (lf 135802102669491) (lf 135802102669491)) (node (lf 761931) (lf 7896071253637961613364) (lf 761931) (lf 761931)) (node (lf 139104664330421) (lf 17181925504) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 303139) (lf 10940039198) (lf 1071947978161651750) (lf 303139)) (node (lf 8389107757) (lf 864777994169024542) (lf 8389107757) (lf 8389107757)) (node (lf 140752589668568) (lf 1008923970718318670) (lf 140752589668568) (lf 140752589668568)) (node (lf 9445881521099734106334) (lf 1107960283043069960) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1138823) (lf 141304358904033) (lf 9445777875628221857800) (lf 1138823)) (node (lf 1026919682161262724) (lf 1335336) (lf 8560262118987189125158) (lf 1026919682161262724)) (node (lf 17114341567) (lf 8264952079822667284510) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 9372081014206750490710) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3408175) (lf 9076689875064563744782) (lf 11476770955)) (node (lf 130304812884109) (lf 1135023667417153620) (lf 8707908139066776682552) (lf 130304812884109)) (node (lf 118760544960648) (lf 1080969471201902632) (lf 118760544960648) (lf 118760544960648)) (node (lf 15906726059) (lf 1071941932995690510) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731948684) (lf 3408225) (lf 9003056024455457079316) (lf 9731948684)) (node (lf 16308953267) (lf 100065222246416) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771093) (lf 131952938975276) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946225) (lf 118757658394672) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 466953) (lf 9664225296) (lf 8781397866791225835556) (lf 466953)) (node (lf 35737953558569) (lf 1144013269854748700) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 8265060179407863906358) (lf 1810525) (lf 1810525)) (node (lf 1144050111280365750) (lf 8707529810309797806088) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 972854491231944716) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1135014320024813612) (lf 1107986671322202160) (lf 8486322024707295297670)) (node (lf 106115624304824) (lf 9298077834343338311710) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906709733) (lf 698134917183275016) (lf 15906709733) (lf 15906709733))) (node (node (lf 112709673787531) (lf 3178809) (lf 9002686729286012026900) (lf 112709673787531)) (node (lf 91277957943850287122169870) (lf 1135039060579942512) (lf 129755660517446) (lf 91277957943850287122169870)) (node (lf 59929625468997) (lf 1080980466318344232) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091627) (lf 747682760361295894) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46731190509587) (lf 3244397) (lf 747680004737122326) (lf 46731190509587)) (node (lf 103916265447573) (lf 9298239956233342550032) (lf 103916265447573) (lf 103916265447573)) (node (lf 103366625961301253300994070) (lf 7896125293534955274286) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153054011731837160) (lf 16845930564) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 2080563215) (lf 105564055535644) (lf 8707691955289546227748) (lf 2080563215)) (node (lf 516139) (lf 1008918473160097820) (lf 516139) (lf 516139)) (node (lf 16980353229) (lf 8855392024062220468288) (lf 16980353229) (lf 16980353229)) (node (lf 70926889558077) (lf 6789140484234552836104) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1006706695) (lf 3326217) (lf 9076842996352382992396) (lf 1006706695)) (node (lf 57727112224777) (lf 12215148598) (lf 1062968266563715120) (lf 57727112224777)) (node (lf 11953940561512599404548) (lf 864785690750451752) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927751) (lf 1130531058946473992) (lf 7449927751) (lf 7449927751))) (node (node (lf 43433863536647) (lf 3260741) (lf 9076545763175022510100) (lf 43433863536647)) (node (lf 26941189365801) (lf 1008885487810871312) (lf 130857453863016) (lf 26941189365801)) (node (lf 1062970472097415308) (lf 7527055302971760164908) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007368016167116) (lf 891802896575283236) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5838725143) (lf 3309943) (lf 7969822184643240591382) (lf 5838725143)) (node (lf 65424767508519) (lf 105557411561500) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 117659421818926) (lf 1777753) (lf 1777753)) (node (lf 68727329300533) (lf 15570526312) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 4362330129) (lf 139651063988252) (lf 9002983975657512042532) (lf 4362330129)) (node (lf 1400987) (lf 14362001436) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 13690847308) (lf 17114587351) (lf 17114587351)) (node (lf 70927023792239) (lf 8781397851398063046664) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 8560027918612425900046) (lf 13355835527)) (node (lf 1417261) (lf 1080976073842098252) (lf 108863999754296) (lf 1417261)) (node (lf 12027736550504384708614) (lf 1135002771930857512) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 1071941932861472780) (lf 1908841) (lf 1908841))) (node (node (lf 783713206245908614) (lf 3490127) (lf 9076626827968315326484) (lf 783713206245908614)) (node (lf 35737416572945) (lf 1134986279256391696) (lf 9445804941206451241048) (lf 35737416572945)) (node (lf 16309182611) (lf 918828887218683948) (lf 16309182611) (lf 16309182611)) (node (lf 110621361578709332567834670) (lf 882796796832153638) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7896026205551422750854) (lf 3506559) (lf 8560262110191096102934) (lf 7896026205551422750854)) (node (lf 135802102669479) (lf 1135001672419213340) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608356753915930) (lf 1008905279020580916) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1103514964915290292) (lf 1108013062084804712) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1351843) (lf 1134993975838007326) (lf 7305739406784581795878) (lf 1351843)) (node (lf 16980123837) (lf 1008893184392364062) (lf 16980123837) (lf 16980123837)) (node (lf 827459) (lf 1080987063388209230) (lf 827459) (lf 827459)) (node (lf 9408965512754617893054) (lf 7969822176946659196936) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 90117) (lf 70927023743073) (lf 108860778528776) (lf 90117)) (node (lf 29140078370853) (lf 95668450738216) (lf 107763280150566) (lf 29140078370853)) (node (lf 4362592311) (lf 7084324430306089467934) (lf 4362592311) (lf 4362592311)) (node (lf 942187) (lf 17046683726) (lf 942187) (lf 942187))) (node (node (lf 1122313) (lf 3211559) (lf 891790796242944014) (lf 1122313)) (node (lf 59926672416781) (lf 123156241842254) (lf 118759604551736) (lf 59926672416781)) (node (lf 14564253893) (lf 1080962874132037672) (lf 14564253893) (lf 14564253893)) (node (lf 1621357445551800360) (lf 738675560569667598) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 26939175854093) (lf 3359063) (lf 118757188632596) (lf 26939175854093)) (node (lf 91882494582086001678942224) (lf 8855211853688846254096) (lf 9445840982098098176110) (lf 91882494582086001678942224)) (node (lf 64327403610133) (lf 9371864818334892130348) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203907735727) (lf 1044926383417786406) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 466967) (lf 878288798419763216) (lf 9003074039953478221846) (lf 466967)) (node (lf 135801968320663) (lf 95662746484764) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 117659824472116) (lf 1810587) (lf 1810587)) (node (lf 65428660084791) (lf 6051171642093026263048) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 1335435) (lf 141304224555201) (lf 81373255860236) (lf 1335435)) (node (lf 88859811120685952419553314) (lf 864785697394393132) (lf 9003056034351061729318) (lf 88859811120685952419553314)) (node (lf 17114325167) (lf 8855256897381701435422) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 139653010145376) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 3211569) (lf 9076770939857856561166) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 1135024762163740739) (lf 108864805060676) (lf 8707709974640019669132)) (node (lf 1663051) (lf 13690830888) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 85222083657748) (lf 1941613) (lf 1941613))) (node (node (lf 82814444134824463330082835) (lf 3260771) (lf 9076870022348193775636) (lf 82814444134824463330082835)) (node (lf 64325255864357) (lf 105562780467216) (lf 64325255864357) (lf 64325255864357)) (node (lf 9002984002601856041108) (lf 819750794927980590) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129722695729) (lf 882806692436803640) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269787) (lf 1144021517400522768) (lf 11006246948) (lf 1269787)) (node (lf 4362543145) (lf 12214255644) (lf 4362543145) (lf 4362543145)) (node (lf 6241820749) (lf 123157516910646) (lf 6241820749) (lf 6241820749)) (node (lf 2056315) (lf 675614714117668872) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 8707691942095406694412) (lf 10000343173)) (node (lf 31339370061863) (lf 1008901984982138926) (lf 972886377069330480) (lf 31339370061863)) (node (lf 140750441906360) (lf 116558836432926) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906676933) (lf 1130493675550572552) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835717) (lf 3473723) (lf 90169885884436) (lf 112711552835717)) (node (lf 131403384971407) (lf 17046683715) (lf 8560262136579375169606) (lf 131403384971407)) (node (lf 130305886871749) (lf 14362001448) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 16845553686) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136283283) (lf 3342703) (lf 9076545764274534137878) (lf 117110136283283)) (node (lf 134702322458773) (lf 810734797835190300) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 954858784151945262) (lf 135804250415303) (lf 135804250415303)) (node (lf 1990771) (lf 1098986071620747332) (lf 1990771) (lf 1990771))) (node (node (lf 999886538786652302) (lf 116561319460892) (lf 7969885242734605287460) (lf 999886538786652302)) (node (lf 1548467) (lf 131948912164892) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 8855446067257749012544) (lf 8523620447) (lf 8523620447)) (node (lf 114852565098911132447113276) (lf 8781388844198808289288) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2617368583) (lf 3391763) (lf 675618012652552206) (lf 2617368583)) (node (lf 1400875) (lf 1008911880586788928) (lf 1108013059601662000) (lf 1400875)) (node (lf 13758931077) (lf 1080958476085461032) (lf 13758931077) (lf 13758931077)) (node (lf 16040927463) (lf 738675560435449868) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365067) (lf 3227975) (lf 1044916484390125588) (lf 87420906365067)) (node (lf 26941189333009) (lf 86871082516496) (lf 134156257230956) (lf 26941189333009)) (node (lf 12322920488879339945998) (lf 98967589650476) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298240007367613317292) (lf 16845668388) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118208171532435) (lf 3391869) (lf 108861718052886) (lf 118208171532435)) (node (lf 93694038668630720082395158) (lf 131948911853596) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622509781) (lf 9371954891426951331886) (lf 123709622509781) (lf 123709622509781)) (node (lf 13724904574675183108148) (lf 16846274670) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 4362313745) (lf 864780749256523806) (lf 9076870031144286797860) (lf 4362313745)) (node (lf 4362575925) (lf 1135039055815114780) (lf 4362575925) (lf 4362575925)) (node (lf 12987084341976450695256) (lf 123158993305676) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 115457138711704186634616894) (lf 882780298319101960) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 548871) (lf 70926889525313) (lf 130851011411976) (lf 548871)) (node (lf 88255274414894044026257412) (lf 116561319460904) (lf 118758396592166) (lf 88255274414894044026257412)) (node (lf 8523341879) (lf 94568603549726) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 138552693194836) (lf 1990885) (lf 1990885))) (node (node (lf 9731907719) (lf 3326247) (lf 1071934784022118414) (lf 9731907719)) (node (lf 90673421238059478307651596) (lf 139651063988302) (lf 134152767569976) (lf 90673421238059478307651596)) (node (lf 14564253833) (lf 1080963973643681832) (lf 14564253833) (lf 14564253833)) (node (lf 131957033582820) (lf 882790748645785614) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 26939175837705) (lf 3359067) (lf 134150351650836) (lf 26939175837705)) (node (lf 1466419) (lf 783705505234534416) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 8265105209906579554348) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372026984762366017710) (lf 1130534359494672422) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5973155863) (lf 878296495001272336) (lf 9445840933719586553878) (lf 5973155863)) (node (lf 9076626847213796245654) (lf 1080959575597105180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826971) (lf 138550545711156) (lf 1826971) (lf 1826971)) (node (lf 113039213249465437307715638) (lf 8559928836122088685576) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 7158066364012550996100) (lf 1157564759124213952) (lf 90169349013516) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 954870334929666092) (lf 9076870032243798425638) (lf 100617059360903)) (node (lf 4362543153) (lf 7896071241543333707806) (lf 4362543153) (lf 4362543153)) (node (lf 7047258181) (lf 9372081028500401651824) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957921293) (lf 3424565) (lf 9076870019049658892302) (lf 24740957921293)) (node (lf 26941189316623) (lf 1135030262339436640) (lf 134153572876356) (lf 26941189316623)) (node (lf 15772262603) (lf 123151745400872) (lf 15772262603) (lf 15772262603)) (node (lf 62129722662989) (lf 16845537300) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 12013723795) (lf 3228009) (lf 738672805482364950) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 1080943082922950672) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254343) (lf 9371765740242601426990) (lf 65426915254343) (lf 65426915254343)) (node (lf 111225898279995991999184944) (lf 1044936279022436408) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 221195) (lf 94568939094044) (lf 1071946878650023972) (lf 221195)) (node (lf 105565532897460) (lf 954868679756480540) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241755165) (lf 8265060184905422045248) (lf 6241755165) (lf 6241755165)) (node (lf 1007723) (lf 7969669054559328321544) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 108861046964236) (lf 11074117765)) (node (lf 57728185999399) (lf 1144021519413788718) (lf 15570108464) (lf 57728185999399)) (node (lf 680003) (lf 9298167906335885885470) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 137997836484616) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891447050372) (lf 3375425) (lf 9002749779680795328532) (lf 918828891447050372)) (node (lf 131404458745999) (lf 79167521783824) (lf 127557845188696) (lf 131404458745999)) (node (lf 121509793800333) (lf 16107044904) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091597) (lf 1098963531296833558) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 116560313360530) (lf 3482023) (lf 972859988790083606) (lf 116560313360530)) (node (lf 9002839869819446395028) (lf 1080950779503951900) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 11677581358) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662515) (lf 1044943975603830854) (lf 16443662515) (lf 16443662515))) (node (node (lf 253981) (lf 131952334995484) (lf 129753378816036) (lf 253981)) (node (lf 1564851) (lf 963886874261880860) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 131954281152576) (lf 6376054815) (lf 6376054815)) (node (lf 139104664527069) (lf 747672308155727880) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4765048839) (lf 3473693) (lf 8559964868217642598414) (lf 4765048839)) (node (lf 11745468587) (lf 12885450816) (lf 1099009158747635760) (lf 11745468587)) (node (lf 117111747289221) (lf 864786790262095912) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 882790748511567884) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938927759) (lf 3391821) (lf 1107966880112836628) (lf 96217938927759)) (node (lf 62125695688721) (lf 918813493921382416) (lf 135255903092846) (lf 62125695688721)) (node (lf 7718232147) (lf 100067101294636) (lf 7718232147) (lf 7718232147)) (node (lf 69826572574799) (lf 1062939682415673380) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 118209782210711) (lf 3506557) (lf 118757322850326) (lf 118209782210711)) (node (lf 93696104730989123407757334) (lf 819749693805658140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159866687700) (lf 8264961099116549947444) (lf 123159866687700) (lf 123159866687700)) (node (lf 134706483601589) (lf 16846340214) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 794641) (lf 1008895937332641822) (lf 972868784883105830) (lf 794641)) (node (lf 4094074909) (lf 1144052852273938460) (lf 4094074909) (lf 4094074909)) (node (lf 123709958095064) (lf 138552156323916) (lf 123709958095064) (lf 123709958095064)) (node (lf 141304358887647) (lf 1062924286098276360) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1204357) (lf 141304359002353) (lf 8707836055084459556872) (lf 1204357)) (node (lf 810742502000967812) (lf 131948911853603) (lf 134151559610406) (lf 810742502000967812)) (node (lf 12953575607) (lf 8855220868584682405918) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 9372026971011221946454) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 3457325) (lf 107761669537806) (lf 2885787659)) (node (lf 103915460010125) (lf 14228414548) (lf 8781623057767711047736) (lf 103915460010125)) (node (lf 15637979273) (lf 105558351282216) (lf 15637979273) (lf 15637979273)) (node (lf 109412288176133265261412394) (lf 972862741193359374) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 79724123619464) (lf 3490139) (lf 8781623037976501747732) (lf 79724123619464)) (node (lf 12148170899) (lf 9371729694952907980816) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 123156845821996) (lf 121510599237781) (lf 121510599237781)) (node (lf 1144045712696983726) (lf 108862053597232) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3825377289) (lf 89619861979152) (lf 7969741127546529169444) (lf 3825377289)) (node (lf 35737953558581) (lf 864790088797028380) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 8265006136212335362102) (lf 2056395) (lf 2056395)) (node (lf 140204310323383) (lf 6789068426640514777096) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2483101701) (lf 3162371) (lf 9076545758776975998988) (lf 2483101701)) (node (lf 1035927981531652258) (lf 1080971124496269356) (lf 1044936275599491120) (lf 1035927981531652258)) (node (lf 96718788228421268288241712) (lf 8265060166213724373022) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852564549) (lf 2056219) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217805837) (lf 3473719) (lf 82473304375316) (lf 42334217805837)) (node (lf 91276186993368266130636814) (lf 16107044931) (lf 9003083072441500418116) (lf 91276186993368266130636814)) (node (lf 1679437) (lf 139646433083432) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 1098963531162615828) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220629) (lf 3506539) (lf 8560027923010472411158) (lf 1220629)) (node (lf 134702322573477) (lf 117657408552976) (lf 134702322573477) (lf 134702322573477)) (node (lf 47834326425623) (lf 105564793733166) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303419363561) (lf 1153022670079524920) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1946329101) (lf 98966985670684) (lf 7305739405685070168100) (lf 1946329101)) (node (lf 516157) (lf 12885426204) (lf 516157) (lf 516157)) (node (lf 16980386013) (lf 12885540928) (lf 16980386013) (lf 16980386013)) (node (lf 2056427) (lf 9076473698983914684424) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221798021) (lf 3211529) (lf 134149814779916) (lf 13221798021)) (node (lf 57727649128485) (lf 13087703092) (lf 16509747248) (lf 57727649128485)) (node (lf 1728707) (lf 138549069316126) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 10402988040) (lf 7047274567) (lf 7047274567))) (node (node (lf 43432789811215) (lf 3178821) (lf 8560036929110215540756) (lf 43432789811215)) (node (lf 1071961176664260750) (lf 864770297587531792) (lf 135254426697816) (lf 1071961176664260750)) (node (lf 1062962225558880396) (lf 17046683688) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127590573) (lf 137999715532836) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1237015) (lf 3162487) (lf 1153003976569258006) (lf 1237015)) (node (lf 65424767508531) (lf 95660598951964) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076770979996205891734) (lf 116559910174766) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 1153030366660919366) (lf 2007157) (lf 2007157))) (node (node (lf 253969) (lf 1597468) (lf 140748495257636) (lf 253969)) (node (lf 1466539) (lf 1144030862041055260) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 139650862661696) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513899808129212) (lf 7969741112153366380552) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355786375) (lf 3490079) (lf 6125057700878335901710) (lf 13355786375)) (node (lf 15772016811) (lf 954875276826345539) (lf 107764488110136) (lf 15772016811)) (node (lf 47834057990151) (lf 1008901980485435432) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 972862741059141644) (lf 16577781927) (lf 16577781927))) (node (node (lf 711647915559436422) (lf 3408207) (lf 8560117993903508357140) (lf 711647915559436422)) (node (lf 35737416605713) (lf 1008885487810969616) (lf 140753998184566) (lf 35737416605713)) (node (lf 14295916691) (lf 8855301941074556616748) (lf 14295916691) (lf 14295916691)) (node (lf 61030076637231) (lf 91269867372582) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 963870386419851410) (lf 3408255) (lf 134150485868566) (lf 963870386419851410)) (node (lf 105015777091751) (lf 1008900880973791260) (lf 105015777091751) (lf 105015777091751)) (node (lf 761883) (lf 8265006135112823734324) (lf 761883) (lf 761883)) (node (lf 1135041812513980628) (lf 1044953871208480856) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 319523) (lf 10603749406) (lf 1098969576328527910) (lf 319523)) (node (lf 8389107741) (lf 918821190502776862) (lf 8389107741) (lf 8389107741)) (node (lf 140752589652184) (lf 1080981565829988430) (lf 140752589652184) (lf 140752589652184)) (node (lf 9445881521099734106302) (lf 1152996279987863560) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1204359) (lf 141304358904001) (lf 9445795890026731372552) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1597480) (lf 8781623047872106397734) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 98966650126366) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 131956428636256) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3457327) (lf 118756785979406) (lf 13624254603)) (node (lf 846771849111306380) (lf 1144030862041055299) (lf 9003056044246666379320) (lf 846771849111306380)) (node (lf 127556637982856) (lf 12885426216) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943819) (lf 1130534357884059662) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731948680) (lf 3490145) (lf 9076843000750429503508) (lf 9731948680)) (node (lf 16308920467) (lf 864770298527350800) (lf 16308920467) (lf 16308920467)) (node (lf 134704470204565) (lf 138550008840236) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926084202601) (lf 127553751547952) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 729097) (lf 13087408144) (lf 9002758795676143108132) (lf 729097)) (node (lf 4362543159) (lf 864791188308672540) (lf 4362543159) (lf 4362543159)) (node (lf 6510321749) (lf 112162400469046) (lf 6510321749) (lf 6510321749)) (node (lf 1144050111280234678) (lf 8781316786604770230280) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 1062926485121531916) (lf 2483200005)) (node (lf 26940786663461) (lf 1144008874291871788) (lf 1153022668266995760) (lf 26940786663461)) (node (lf 1153027620231151800) (lf 1080950779504345118) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 698136016694919176) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835723) (lf 3277113) (lf 9076473705580984451092) (lf 112711552835723)) (node (lf 91277957943850287122137102) (lf 16912769148) (lf 130855172161606) (lf 91277957943850287122137102)) (node (lf 51132458639373) (lf 14227767336) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057873101) (lf 85222217875478) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3557007381) (lf 3309933) (lf 7305658333195195957270) (lf 3557007381)) (node (lf 134702859493557) (lf 138548129792016) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038939215151126) (lf 8265060175009817395246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507124990184) (lf 972885282054144068) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 86441664369572064459407374) (lf 107215269134364) (lf 9002839860469435924516) (lf 86441664369572064459407374)) (node (lf 516123) (lf 1080976068271767580) (lf 516123) (lf 516123)) (node (lf 1135030266232471756) (lf 116561118134336) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 68727329366077) (lf 90169080578056) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1543577607) (lf 3522827) (lf 9003074034455920082956) (lf 1543577607)) (node (lf 31339370061833) (lf 13087719478) (lf 1071975465952673840) (lf 31339370061833)) (node (lf 11953940565910645915652) (lf 918828887084204072) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927719) (lf 1071941932593037320) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863667727) (lf 3293509) (lf 828743699055116308) (lf 43433863667727)) (node (lf 35737416622125) (lf 9663905808) (lf 134155988795496) (lf 35737416622125)) (node (lf 61028197556295) (lf 8264925065921484406828) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167084) (lf 1130512369127571492) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5838921751) (lf 3449251) (lf 8781478923887937257494) (lf 5838921751)) (node (lf 30239992635415) (lf 112155286634524) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 9298122879135705120814) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329169461) (lf 16846225512) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6510092319) (lf 89620801191966) (lf 9076770951952484466724) (lf 6510092319)) (node (lf 2056363) (lf 1135024762163740700) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 1144026463994495052) (lf 14967038111) (lf 14967038111)) (node (lf 69826975227999) (lf 9002758780282980319240) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 11208417415) (lf 3227941) (lf 747675606690611214) (lf 11208417415)) (node (lf 26941055131661) (lf 13690830915) (lf 7969885253729721565240) (lf 26941055131661)) (node (lf 15503909063) (lf 1144009971319816232) (lf 15503909063) (lf 15503909063)) (node (lf 1621357445551800420) (lf 1098963530625744908) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 783713206178758790) (lf 3539279) (lf 107762072190996) (lf 783713206178758790)) (node (lf 62126769446953) (lf 1143993478645350416) (lf 9445840970003470270552) (lf 62126769446953)) (node (lf 8929188018558074372242) (lf 7822338316140471222316) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140203907735787) (lf 891803996086911014) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 188437) (lf 3539327) (lf 8781623039076013375510) (lf 188437)) (node (lf 135802102669463) (lf 1144008871808172060) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827037) (lf 12080234548) (lf 1827037) (lf 1827037)) (node (lf 9298262528114529304756) (lf 1130537662727225452) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1368227) (lf 1144021518340046878) (lf 101166210285606) (lf 1368227)) (node (lf 12685058221) (lf 1080950779504033822) (lf 12685058221) (lf 12685058221)) (node (lf 827427) (lf 15033172046) (lf 827427) (lf 827427)) (node (lf 2105473) (lf 8560117987306438590472) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 286725) (lf 70927023743041) (lf 118756383326216) (lf 286725)) (node (lf 88255274414894044227608610) (lf 107214061027368) (lf 9445615762534310641702) (lf 88255274414894044227608610)) (node (lf 4362592303) (lf 7527046288075924013086) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 117661971955796) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1140924421) (lf 3227943) (lf 9529851918) (lf 1140924421)) (node (lf 59926403915789) (lf 1335374) (lf 127555697705016) (lf 59926403915789)) (node (lf 15637995717) (lf 12080021544) (lf 15637995717) (lf 15637995717)) (node (lf 1621357445551783976) (lf 747682759824424974) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 26939175854089) (lf 3408215) (lf 127553281785876) (lf 26939175854089)) (node (lf 91882494649641645491191824) (lf 94567664025616) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 64327135043605) (lf 1008900880974069804) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773485231) (lf 1130531060959739942) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 729111) (lf 79167521841168) (lf 9445795897723312766998) (lf 729111)) (node (lf 7010591510958326464662) (lf 954858784151683100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 123157382692916) (lf 1827027) (lf 1827027)) (node (lf 69826975031351) (lf 6124958618387998687240) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1597579) (lf 141303419248833) (lf 9445399575458545303564) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 918828887084204067) (lf 9076843010646034153510) (lf 88859811084653856798556166)) (node (lf 17114325151) (lf 100066161770526) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 9372081019704308629600) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3244337) (lf 8781695092272004923406) (lf 1155085)) (node (lf 1062952877763625100) (lf 15033720928) (lf 118760409858116) (lf 1062952877763625100)) (node (lf 5302231115) (lf 1135019264605519912) (lf 5302231115) (lf 5302231115)) (node (lf 62129722712141) (lf 882790749048438804) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10134659219) (lf 3309923) (lf 9076897043945958047764) (lf 10134659219)) (node (lf 64324987297813) (lf 8855355968876922372112) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 7822239238048180518958) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926084186161) (lf 891813891691561016) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 237595) (lf 107212987154460) (lf 972867685371478052) (lf 237595)) (node (lf 11511056563710617616424) (lf 1135007169977434140) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 8389369941) (lf 9371954895824997842998) (lf 8389369941) (lf 8389369941)) (node (lf 1024123) (lf 6789077433839769534472) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 8707745985290935238668) (lf 11074084997)) (node (lf 26940786663433) (lf 1080959579020197934) (lf 1107994367903711280) (lf 26940786663433)) (node (lf 565315) (lf 8855401012569777553438) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 747682759421771784) (lf 15906676901) (lf 15906676901))) (node (node (lf 774698310208405636) (lf 3506491) (lf 8560027921910960783380) (lf 774698310208405636)) (node (lf 105015105872015) (lf 17047249022) (lf 9076843028238220197958) (lf 105015105872015)) (node (lf 112713566560397) (lf 1080987063388209192) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091621) (lf 972862741730230294) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136283269) (lf 3375473) (lf 828744798566744086) (lf 117110136283269)) (node (lf 6936804533563976614036) (lf 864777994168942620) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 963865983540903982) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913395) (lf 1153029267149291588) (lf 7986913395) (lf 7986913395))) (node (node (lf 999903581552459926) (lf 117660831105052) (lf 9076689887159191650340) (lf 999903581552459926)) (node (lf 1548459) (lf 639004) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 123158187999296) (lf 6510338079) (lf 6510338079)) (node (lf 141304224719085) (lf 9002749773083725561864) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4764852231) (lf 3424537) (lf 7305586271203111387150) (lf 4764852231)) (node (lf 3154485291) (lf 1008913531800387648) (lf 1153049056546455600) (lf 3154485291)) (node (lf 15369674949) (lf 11543085096) (lf 15369674949) (lf 15369674949)) (node (lf 16577798375) (lf 747682759690207244) (lf 16577798375) (lf 16577798375))) (node (node (lf 96216999387275) (lf 3293511) (lf 1062930883168043028) (lf 96216999387275)) (node (lf 62125695688745) (lf 774698303698042896) (lf 135255768875116) (lf 62125695688745)) (node (lf 100949364644899552838074382) (lf 9371756731943835041836) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 972867689868099620) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 3416479) (lf 8560181045397803286550) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 327708) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384981) (lf 131953073193006) (lf 14564384981) (lf 14564384981)) (node (lf 13724936101521842143284) (lf 16375832692) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 6509797393) (lf 878307491057238046) (lf 828753594659766310) (lf 6509797393)) (node (lf 4362575917) (lf 1144046255204073500) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490649) (lf 9298167931624653324364) (lf 141302345490649) (lf 141302345490649)) (node (lf 115457138711704186097745982) (lf 9127198728) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889394241) (lf 134149546344456) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 117660831105064) (lf 127554489745446) (lf 99517413499013)) (node (lf 4228243487) (lf 9297933719155262193694) (lf 4228243487) (lf 4228243487)) (node (lf 1876163) (lf 139652204838996) (lf 1876163) (lf 1876163))) (node (node (lf 9731907717) (lf 3195179) (lf 1152999578522746894) (lf 9731907717)) (node (lf 95119232770189) (lf 963886874261880899) (lf 135252279214136) (lf 95119232770189)) (node (lf 15637995657) (lf 12214255656) (lf 15637995657) (lf 15637995657)) (node (lf 1925227) (lf 891797947900542990) (lf 1925227) (lf 1925227))) (node (node (lf 3288473613) (lf 3391835) (lf 135249863294996) (lf 3288473613)) (node (lf 3691421747) (lf 7822203192758487072784) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771155) (lf 8855401020266358947884) (lf 134704738771155) (lf 134704738771155)) (node (lf 1080995317913796782) (lf 1098969578946330662) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 172041) (lf 783715955024183312) (lf 747687701318516772) (lf 172041)) (node (lf 9076653869361651826838) (lf 11677319196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 139650057355316) (lf 1728715) (lf 1728715)) (node (lf 140204310421719) (lf 9076437670186895654920) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1089541) (lf 9482770506746634698944) (lf 7969732107153134878732) (lf 1089541)) (node (lf 127005875364007) (lf 1008900885470511148) (lf 9445840942515679576102) (lf 127005875364007)) (node (lf 70922862534705) (lf 8855301933377975222302) (lf 70922862534705) (lf 70922862534705)) (node (lf 7047258149) (lf 139654889193596) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143965709) (lf 3359031) (lf 9445840929321540042766) (lf 42333143965709)) (node (lf 61026184060967) (lf 1135030264486920288) (lf 135253084520516) (lf 61026184060967)) (node (lf 13758980235) (lf 131948912164904) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 972862741596012564) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161207443) (lf 3260777) (lf 7305649325995941199894) (lf 14161207443)) (node (lf 101716973740197) (lf 9664315408) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 864786791201767470) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577380161132323242032) (lf 1130531062167699512) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1302683) (lf 107213926793244) (lf 1098968476816900132) (lf 1302683)) (node (lf 12416630964) (lf 963875879145439260) (lf 12416630964) (lf 12416630964)) (node (lf 8389369885) (lf 112163071557696) (lf 8389369885) (lf 8389369885)) (node (lf 2072827) (lf 8707538817509052563464) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 118756651761676) (lf 13221601413)) (node (lf 57727112241161) (lf 1008905283517022260) (lf 15838576688) (lf 57727112241161)) (node (lf 1614019) (lf 131951999451166) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 828747552714588168) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401540) (lf 3408193) (lf 9076536755975767752724) (lf 918828891648401540)) (node (lf 855780147877691534) (lf 774698303697944592) (lf 129756868477016) (lf 855780147877691534)) (node (lf 130305886822541) (lf 1135039055815114792) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091565) (lf 747687708499165220) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 954862087049461892) (lf 3195253) (lf 1071939182068629526) (lf 954862087049461892)) (node (lf 9002857884217955877012) (lf 10603446300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 1135002771931119662) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880275) (lf 1062958374113345606) (lf 16577880275) (lf 16577880275))) (node (node (lf 2080612369) (lf 131954482479132) (lf 130852890460196) (lf 2080612369)) (node (lf 1564843) (lf 1008922871206674460) (lf 1564843) (lf 1564843)) (node (lf 8523604047) (lf 9298239982621621616704) (lf 8523604047) (lf 8523604047)) (node (lf 9445872513900345131228) (lf 6789149491433807593480) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9597689991) (lf 3490077) (lf 8781325797102559870990) (lf 9597689991)) (node (lf 11611234443) (lf 13087801408) (lf 1108016358136594480) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 95662746484776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 891797947766325260) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911371) (lf 3457357) (lf 1153002877057630228) (lf 96217938911371)) (node (lf 35737416605737) (lf 79170072018960) (lf 140753461313646) (lf 35737416605737)) (node (lf 5839151123) (lf 7527136367765052981292) (lf 5839151123) (lf 5839151123)) (node (lf 69826572574767) (lf 1071946881670430756) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782145159) (lf 3539325) (lf 127553416003606) (lf 118209782145159)) (node (lf 101717107957927) (lf 864785690750451740) (lf 101717107957927) (lf 101717107957927)) (node (lf 778333) (lf 100067638165556) (lf 778333) (lf 778333)) (node (lf 139104664461525) (lf 17180917787) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 794689) (lf 1008913529518686238) (lf 1044926379994775590) (lf 794689)) (node (lf 8389107765) (lf 774706000279437342) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942040) (lf 139651667968076) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304358887615) (lf 1071931485487235080) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1335429) (lf 141304359002337) (lf 8781623031379431981064) (lf 1335429)) (node (lf 1026919682631049378) (lf 131952334995496) (lf 135251071254566) (lf 1026919682631049378)) (node (lf 12953575599) (lf 95668115193886) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 138552827412566) (lf 1892547) (lf 1892547))) (node (node (lf 80396297311661228071944203) (lf 3506477) (lf 108861181181966) (lf 80396297311661228071944203)) (node (lf 130304812884133) (lf 14228676692) (lf 9002983986652628320312) (lf 130304812884133)) (node (lf 15638143113) (lf 963875879145439272) (lf 15638143113) (lf 15638143113)) (node (lf 16040960235) (lf 1044920335231418382) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724123619464) (lf 3318163) (lf 9002983966861419020308) (lf 79724123619464)) (node (lf 16308936883) (lf 7822230214356251344912) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771141) (lf 9298167914032467279916) (lf 134704738771141) (lf 134704738771141)) (node (lf 1974385) (lf 1269808) (lf 1974385) (lf 1974385))) (node (node (lf 5972860937) (lf 1080971122617221136) (lf 8560036937906308562980) (lf 5972860937)) (node (lf 31339772813353) (lf 1008905279020367900) (lf 31339772813353) (lf 31339772813353)) (node (lf 1663131) (lf 105565330604086) (lf 1663131) (lf 1663131)) (node (lf 140204310192311) (lf 81372987424776) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 828739301008605196) (lf 4630585349)) (node (lf 1035923583015338118) (lf 11544059948) (lf 1062950674377408560) (lf 1035923583015338118)) (node (lf 141300197744825) (lf 8855355976573503766558) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564517) (lf 1269883) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017446539126980612) (lf 3506487) (lf 7969669061156398088212) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169894) (lf 16107724912) (lf 118760544075846) (lf 91277957943850287122169894)) (node (lf 59928551710789) (lf 963886874261880872) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630956) (lf 1130537656821645332) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1946329107) (lf 3178861) (lf 8781388851895389683734) (lf 1946329107)) (node (lf 134702322573461) (lf 123154966773776) (lf 134702322573461) (lf 134702322573461)) (node (lf 52232641372183) (lf 9371810776238875213870) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303419347177) (lf 891820488761327684) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 85837127663780156267462668) (lf 107214463729692) (lf 101166076067876) (lf 85837127663780156267462668)) (node (lf 499755) (lf 1135012667535654940) (lf 499755) (lf 499755)) (node (lf 14832804045) (lf 1144019866924728384) (lf 14832804045) (lf 14832804045)) (node (lf 2072701) (lf 6125057697579801018376) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7231862348606289805445) (lf 3227913) (lf 140746884644876) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 1135006073083625524) (lf 17180917808) (lf 31338833158153)) (node (lf 1613893) (lf 139648580960286) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 16845438984) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863553039) (lf 3195205) (lf 8781397857995132813332) (lf 43433863553039)) (node (lf 1071961176664227982) (lf 79170071920656) (lf 140751984918616) (lf 1071961176664227982)) (node (lf 1062970472097464460) (lf 1144052852273938472) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307497500845) (lf 828752501791981604) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5838659603) (lf 3252619) (lf 7305739397988488773654) (lf 5838659603)) (node (lf 65425170178103) (lf 98959536488476) (lf 65425170178103) (lf 65425170178103)) (node (lf 9076798002144061472918) (lf 9371900848231422787630) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329415253) (lf 14496784472) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 532511) (lf 138549404860444) (lf 8560262117887677497380) (lf 532511)) (node (lf 1466523) (lf 1008923970718318620) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 9372081002112122585152) (lf 17114603743) (lf 17114603743)) (node (lf 9335178535360133824700) (lf 8560036922513145774088) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10134610055) (lf 3244321) (lf 738668407435853838) (lf 10134610055)) (node (lf 15771984011) (lf 954875284275494988) (lf 7969876246530466807864) (lf 15771984011)) (node (lf 12027664488512300269574) (lf 1080959575597105192) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15503777959) (lf 1044920335097200652) (lf 15503777959) (lf 15503777959))) (node (node (lf 783705509597364358) (lf 3440975) (lf 8707691946493453205524) (lf 783705509597364358)) (node (lf 62126769446957) (lf 1080943082922639376) (lf 9076843038133824847960) (lf 62126769446957)) (node (lf 16309215443) (lf 105564659515436) (lf 16309215443) (lf 16309215443)) (node (lf 69826438291535) (lf 137999849750566) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 963870385950048390) (lf 3441023) (lf 135249997512726) (lf 963870385950048390)) (node (lf 105015777091735) (lf 1080958476085461020) (lf 105015777091735) (lf 105015777091735)) (node (lf 778267) (lf 105565196386356) (lf 778267) (lf 778267)) (node (lf 1135041812513980596) (lf 1071975468972752984) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 352291) (lf 13087522846) (lf 1107976775717486630) (lf 352291)) (node (lf 12953559221) (lf 86866653413406) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 14362001486) (lf 843877) (lf 843877)) (node (lf 9445881521099733975230) (lf 7305739390291907379208) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1335431) (lf 141304358772929) (lf 9076870015751124008968) (lf 1335431)) (node (lf 1368103) (lf 138549404860456) (lf 9076770953051996094502) (lf 1368103)) (node (lf 12819292319) (lf 9297969747952281223198) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 9298240000213807661152) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3506479) (lf 129751902421006) (lf 11476787339)) (node (lf 1062952877763674276) (lf 14362632278) (lf 9445795916415010439224) (lf 1062952877763674276)) (node (lf 1044953874094915720) (lf 1135012667535654952) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16040943787) (lf 698140415546802196) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731932296) (lf 3514795) (lf 9003074038853966594068) (lf 9731932296)) (node (lf 8929043885775664726162) (lf 7822284257551779889168) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406084) (lf 139649520484396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913457) (lf 138004279394352) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 729145) (lf 1134996725959720976) (lf 9076545771971115532324) (lf 729145)) (node (lf 3825655849) (lf 954863182198259740) (lf 3825655849) (lf 3825655849)) (node (lf 6510321741) (lf 116560447045686) (lf 6510321741) (lf 6510321741)) (node (lf 1112522164304265398) (lf 9002677715489687502856) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630683653) (lf 3293443) (lf 1098955282677366796) (lf 4630683653)) (node (lf 31338833174565) (lf 864786796906020910) (lf 13153894448) (lf 31338833174565)) (node (lf 1153027620231151800) (lf 10603839518) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 698139315229851656) (lf 15638241477) (lf 15638241477))) (node (node (lf 95117487743109) (lf 3359035) (lf 6125057704176870785044) (lf 95117487743109)) (node (lf 91277957943849737030778894) (lf 16912449603) (lf 134153707094086) (lf 91277957943849737030778894)) (node (lf 59928551661581) (lf 1135023662652096552) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 882790749182656534) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5704491029) (lf 3342701) (lf 91269531746326) (lf 5704491029)) (node (lf 101716973625493) (lf 139647641436176) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511405016791359471638) (lf 112161863598126) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140753663541484) (lf 1044942876092203076) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 105014031999119) (lf 112155286855708) (lf 107763145932836) (lf 105014031999119)) (node (lf 417835) (lf 13690830876) (lf 417835) (lf 417835)) (node (lf 1826911) (lf 8265105220901695832128) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 7969732104954111623176) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2617319431) (lf 3244301) (lf 9445795892225754628108) (lf 2617319431)) (node (lf 57728186064937) (lf 105564055650368) (lf 1108004263508508720) (lf 57728186064937)) (node (lf 97926681115943859833552900) (lf 954857684640038952) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 698136016963354636) (lf 7986798663) (lf 7986798663))) (node (node (lf 81604190059559036492267526) (lf 3342661) (lf 891794094777827348) (lf 81604190059559036492267526)) (node (lf 26941189365777) (lf 711647908646338576) (lf 135255500439656) (lf 26941189365777)) (node (lf 61029271330887) (lf 95669054717996) (lf 61029271330887) (lf 61029271330887)) (node (lf 8855504637150434525356) (lf 11006148635) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 30238650327059) (lf 3187075) (lf 9002839852772854530070) (lf 30238650327059)) (node (lf 65424633258023) (lf 116553870016540) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401685) (lf 9371909855430677545006) (lf 5973401685) (lf 5973401685)) (node (lf 13724936101522781798484) (lf 15838961772) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 237585) (lf 107212987236382) (lf 8707908128071660404772) (lf 237585)) (node (lf 2056347) (lf 15033171996) (lf 2056347) (lf 2056347)) (node (lf 17114587295) (lf 116561923440716) (lf 17114587295) (lf 17114587295)) (node (lf 69826975227967) (lf 9076545756577952743432) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 13355901063) (lf 3309861) (lf 91268994875406) (lf 13355901063)) (node (lf 26941055082509) (lf 13691805772) (lf 8560181064089500958776) (lf 26941055082509)) (node (lf 14430036103) (lf 819754091852234792) (lf 14430036103) (lf 14430036103)) (node (lf 13282160193960349040680) (lf 1107970729880502284) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1187857) (lf 3375445) (lf 8707745989688981749780) (lf 1187857)) (node (lf 62125695639569) (lf 6420241635954756255760) (lf 9076870068527682142312) (lf 62125695639569)) (node (lf 1744981) (lf 7896125292435443646508) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 11141341222) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1543675913) (lf 3342721) (lf 9076770944255903072278) (lf 1543675913)) (node (lf 100617327796375) (lf 810743593928343580) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810643) (lf 1135006070466002996) (lf 1810643) (lf 1810643)) (node (lf 1135041811574325428) (lf 1153052356893474926) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1400995) (lf 94560953106467) (lf 8560118003799113007142) (lf 1400995)) (node (lf 16980091061) (lf 10603528222) (lf 16980091061) (lf 16980091061)) (node (lf 942183) (lf 1144037459110920270) (lf 942183) (lf 942183)) (node (lf 70927023841393) (lf 8707691939896383438856) (lf 70927023841393) (lf 70927023841393)))))) (node (node (node (node (node (lf 548869) (lf 70927023611969) (lf 127552476479496) (lf 548869)) (node (lf 88255274378863047984037892) (lf 112155286634531) (lf 108862791794726) (lf 88255274378863047984037892)) (node (lf 8523358271) (lf 8264916051025648255006) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 123159530176596) (lf 1892581) (lf 1892581))) (node (node (lf 2751602697) (lf 3260711) (lf 972855590743572494) (lf 2751602697)) (node (lf 90671650296583557193433100) (lf 639043) (lf 129754720993336) (lf 90671650296583557193433100)) (node (lf 13356277897) (lf 963870381587218472) (lf 13356277897) (lf 13356277897)) (node (lf 16175145191) (lf 85221681004558) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288473615) (lf 3424599) (lf 129752305074196) (lf 3288473615)) (node (lf 91882494649641645491159056) (lf 9297933711458680799248) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 102762089264516544363790356) (lf 11543363628) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203773452463) (lf 1062940781927301158) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825393673) (lf 107212047712272) (lf 9076870023447705403414) (lf 3825393673)) (node (lf 9076653869361651925158) (lf 963865983540641820) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 9371954894725486215220) (lf 1827019) (lf 1827019)) (node (lf 13798732086116386390070) (lf 639585917098639368) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 1335443) (lf 1157564759124345056) (lf 6789140486433576091660) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 918828892922937388) (lf 9445777892120896274470) (lf 88859811120682653817520134)) (node (lf 1581121) (lf 7527136360068471586846) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 138554572243056) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957888523) (lf 3309873) (lf 9076842997451894620174) (lf 24740957888523)) (node (lf 1433647) (lf 15033172035) (lf 127556503011396) (lf 1433647)) (node (lf 7181295691) (lf 1144026463994478632) (lf 7181295691) (lf 7181295691)) (node (lf 68726792478797) (lf 891797948303196180) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12013707411) (lf 3178857) (lf 9445831925420820168724) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 112159850332176) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834291348) (lf 8264961095818015064110) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 70926084153393) (lf 12349300792) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 253979) (lf 10939072540) (lf 1044925280483147812) (lf 253979)) (node (lf 106115288719541) (lf 918839882200645660) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820701) (lf 131953610063926) (lf 6241820701) (lf 6241820701)) (node (lf 1040507) (lf 7305586267904576503816) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 9002893890470824935436) (lf 13221568645)) (node (lf 57727649128487) (lf 11678277678) (lf 1153030364848504880) (lf 57727649128487)) (node (lf 581699) (lf 117658348077086) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1130494775062216712) (lf 16443547845) (lf 16443547845))) (node (node (lf 918813498284261508) (lf 3522875) (lf 8707601874500905631764) (lf 918813498284261508)) (node (lf 131404458746023) (lf 1144052852273938499) (lf 9003083073541012045894) (lf 131404458746023)) (node (lf 130305886871693) (lf 15033172008) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823949) (lf 1044920335768289302) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 98966046916740) (lf 3408241) (lf 891795194289455126) (lf 98966046916740)) (node (lf 9002857885867424759972) (lf 918821190502694940) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 1008901980485697582) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896691) (lf 13288824902) (lf 16577896691) (lf 16577896691))) (node (node (lf 999903581552459918) (lf 123156241842204) (lf 118758262374436) (lf 999903581552459918)) (node (lf 1548443) (lf 138546787237916) (lf 1548443) (lf 1548443)) (node (lf 6376054863) (lf 9298167925027583557696) (lf 6376054863) (lf 6376054863)) (node (lf 141304224653533) (lf 9076536749378697986056) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2617434119) (lf 3375389) (lf 82472901722126) (lf 2617434119)) (node (lf 3154468875) (lf 1080969474624847936) (lf 1071986461069115440) (lf 3154468875)) (node (lf 14295801989) (lf 1135001672419213352) (lf 14295801989) (lf 14295801989)) (node (lf 15638257863) (lf 85221546786828) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365063) (lf 3342663) (lf 1071938082557001748) (lf 87420906365063)) (node (lf 35737416622097) (lf 783705503087001616) (lf 140753327095916) (lf 35737416622097)) (node (lf 5839167571) (lf 7084369473998944649260) (lf 5839167571) (lf 5839167571)) (node (lf 62129856929871) (lf 1044925283906158628) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 100615985488007) (lf 3441021) (lf 8707754997987748134934) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 138546786926620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272279) (lf 138550143057966) (lf 15101272279) (lf 15101272279)) (node (lf 139104664576213) (lf 16846323828) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6510092317) (lf 107212987547678) (lf 882796790993518630) (lf 6510092317)) (node (lf 8389140541) (lf 16912449564) (lf 8389140541) (lf 8389140541)) (node (lf 141302345474265) (lf 9371954907919625748556) (lf 141302345474265) (lf 141302345474265)) (node (lf 115457101795695841518534718) (lf 972852292208689160) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1106053) (lf 70926084087873) (lf 135249057988616) (lf 1106053)) (node (lf 125906229502117) (lf 123156241842216) (lf 129753513033766) (lf 125906229502117)) (node (lf 8523341871) (lf 7084333437505344225310) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 123159664394326) (lf 1876131) (lf 1876131))) (node (node (lf 79174032212100) (lf 3375405) (lf 101164599672846) (lf 79174032212100)) (node (lf 130303739125925) (lf 1008922877850550356) (lf 140749837434936) (lf 130303739125925)) (node (lf 15638143173) (lf 1135007169977434152) (lf 15638143173) (lf 15638143173)) (node (lf 7449976939) (lf 10403037198) (lf 7449976939) (lf 7449976939))) (node (node (lf 3288473609) (lf 3440987) (lf 140747421515796) (lf 3288473609)) (node (lf 3557187603) (lf 8855220860888101011472) (lf 3557187603) (lf 3557187603)) (node (lf 119311307530389) (lf 117659287601196) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144046262788374702) (lf 101165472088112) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 466965) (lf 864780748316999696) (lf 6789149506826970382372) (lf 466965)) (node (lf 9076653868811560468630) (lf 1135002771930857500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 9372080995515052818484) (lf 2056403) (lf 2056403)) (node (lf 140204310421687) (lf 5534689829625983565832) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 872488965) (lf 1157564758318907584) (lf 9002749775282748817420) (lf 872488965)) (node (lf 127005338427527) (lf 1008913530458210348) (lf 891813885987192880) (lf 127005338427527)) (node (lf 8657575993) (lf 105563719991326) (lf 8657575993) (lf 8657575993)) (node (lf 7315693637) (lf 85221681618958) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217707533) (lf 3408183) (lf 675621311187435540) (lf 42334217707533)) (node (lf 61026184060943) (lf 16107044899) (lf 140750642741316) (lf 61026184060943)) (node (lf 15772246155) (lf 639016) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930605) (lf 1044920335634071572) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161436819) (lf 3309929) (lf 90170020102166) (lf 14161436819)) (node (lf 101716973740181) (lf 1143993478645661712) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254295) (lf 8265006131814288850990) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107241) (lf 1071957876786708536) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269907) (lf 95668450738204) (lf 1107975676205858852) (lf 1269907)) (node (lf 12886417590) (lf 1008911876090232860) (lf 12886417590) (lf 12886417590)) (node (lf 15101305045) (lf 1008911876090347584) (lf 15101305045) (lf 15101305045)) (node (lf 2089211) (lf 8781325793804024987656) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 127552744914956) (lf 11074183301)) (node (lf 31339370061861) (lf 1080962877555081268) (lf 15972810800) (lf 31339370061861)) (node (lf 1630403) (lf 9298239963929923944478) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 1130504670667014152) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3522881) (lf 747678905225494548) (lf 1171471)) (node (lf 1071961176664260774) (lf 783705503086903312) (lf 130856380121176) (lf 1071961176664260774)) (node (lf 1062970472097464516) (lf 1144046255204073512) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057627309) (lf 1130494776941264932) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 954862087049461892) (lf 3277173) (lf 1098960780235505686) (lf 954862087049461892)) (node (lf 9002857885867424645268) (lf 1134993975837704220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 7896161322331974303790) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880243) (lf 1071965573368102982) (lf 16577880243) (lf 16577880243))) (node (node (lf 4362330141) (lf 1335324) (lf 134151425392676) (lf 4362330141)) (node (lf 1564827) (lf 1080980466318344220) (lf 1564827) (lf 1564827)) (node (lf 6375989279) (lf 9372026958916594040896) (lf 6375989279) (lf 6375989279)) (node (lf 9445872513900345131196) (lf 7305658325498614562824) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10134560903) (lf 3522845) (lf 9002686725987477143566) (lf 10134560903)) (node (lf 15772000427) (lf 1144019869408149568) (lf 1153052355081388080) (lf 15772000427)) (node (lf 1630279) (lf 954858784151683112) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 10403020812) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911367) (lf 3490125) (lf 101165002326036) (lf 96217938911367)) (node (lf 26941055115281) (lf 954842291477217296) (lf 135256305746036) (lf 26941055115281)) (node (lf 14430150867) (lf 864785691690139692) (lf 14430150867) (lf 14430150867)) (node (lf 62129856700463) (lf 1130534359360454692) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 819742003734659206) (lf 3359103) (lf 129752439291926) (lf 819742003734659206)) (node (lf 101717107957911) (lf 918828887084204060) (lf 101717107957911) (lf 101717107957911)) (node (lf 761939) (lf 7822284277342989189172) (lf 761939) (lf 761939)) (node (lf 139104664461493) (lf 17180917883) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10625756967207314882576) (lf 1080971123556745246) (lf 1062940778772693030) (lf 10625756967207314882576)) (node (lf 4094009373) (lf 783713199668396062) (lf 4094009373) (lf 4094009373)) (node (lf 140752589668572) (lf 14227767374) (lf 140752589668572) (lf 140752589668572)) (node (lf 140204310388927) (lf 1098953083654111240) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1597573) (lf 141304359002305) (lf 9076770936559321677832) (lf 1597573)) (node (lf 1026915284114751620) (lf 131954482479144) (lf 140748629475366) (lf 1026915284114751620)) (node (lf 12953575583) (lf 9371729702649489375262) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 139652339056726) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3359023) (lf 7969885230639977381902) (lf 9597722763)) (node (lf 130303739076749) (lf 1135023662652096579) (lf 9076770962947600744504) (lf 130303739076749)) (node (lf 127557845958852) (lf 1008911876090232872) (lf 127557845958852) (lf 127557845958852)) (node (lf 15906726091) (lf 1062934733740933134) (lf 15906726091) (lf 15906726091))) (node (node (lf 79724123619464) (lf 3375457) (lf 8707908119275567382548) (lf 79724123619464)) (node (lf 12282388627) (lf 98965710602256) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 9371954890327439704108) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946281) (lf 2056240) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5973155861) (lf 10939924496) (lf 8707610890496253411364) (lf 5973155861)) (node (lf 3825655861) (lf 12080021532) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956932425629850) (lf 7896125297933001785398) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1144050111280365782) (lf 7969660047360073564168) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 2483134469) (lf 3195139) (lf 9395634188) (lf 2483134469)) (node (lf 1035927981061849222) (lf 13087637548) (lf 1098979471933243440) (lf 1035927981061849222)) (node (lf 141300197728441) (lf 112160789856286) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778560549) (lf 130852286586990) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743115) (lf 3522871) (lf 8707538824106122330132) (lf 95117487743115)) (node (lf 91277957880799342247591950) (lf 1135039058432458864) (lf 127556637229126) (lf 91277957880799342247591950)) (node (lf 42336231399437) (lf 1008922871206674472) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016382146554406048989228) (lf 738675561106538518) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3556941843) (lf 3195245) (lf 9076536757075279380502) (lf 3556941843)) (node (lf 103916265447589) (lf 131951059927056) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 918829986730311726) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153054011731837160) (lf 13154607172) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1302559) (lf 107214597963804) (lf 8560118002699601379364) (lf 1302559)) (node (lf 516147) (lf 1144019866924613660) (lf 516147) (lf 516147)) (node (lf 16980353237) (lf 8265096213702441074752) (lf 16980353237) (lf 16980353237)) (node (lf 70926889558125) (lf 738665108900970504) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1105927) (lf 3293449) (lf 8707836057283482812428) (lf 1105927)) (node (lf 57728185999397) (lf 864791194952532022) (lf 1044953867785797680) (lf 57728185999397)) (node (lf 11953940565911115702338) (lf 783720896249823272) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7986864231) (lf 1044920334828765192) (lf 7986864231) (lf 7986864231))) (node (node (lf 43433863536651) (lf 3227973) (lf 9002758786880050085908) (lf 43433863536651)) (node (lf 8781505959233624260750) (lf 954842291477118992) (lf 129757942218856) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 7084333445201925619756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 882795697320525860) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3691241495) (lf 3277175) (lf 101165136543766) (lf 3691241495)) (node (lf 31339772698647) (lf 100059182333980) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 8855401021365870575662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329415221) (lf 16846094424) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 794655) (lf 138551552344092) (lf 8707836070477622345764) (lf 794655)) (node (lf 2056371) (lf 1080981565829988380) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 1008918473160114252) (lf 15101321375) (lf 15101321375)) (node (lf 2089087) (lf 8707610875103090622472) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 90169483231246) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 1008918479804039244) (lf 9445615772429915291704) (lf 8633859947400709554314)) (node (lf 12027736546106338197510) (lf 11677319208) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266164902) (lf 1062934733606715404) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 783713206245908618) (lf 3457359) (lf 9002839851673342902292) (lf 783713206245908618)) (node (lf 62125695672337) (lf 9664004112) (lf 9076870059731589120088) (lf 62125695672337)) (node (lf 14430134419) (lf 9371810775139363586092) (lf 14430134419) (lf 14430134419)) (node (lf 69826438094895) (lf 828753601303609382) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 963870386419851398) (lf 3473791) (lf 140747555733526) (lf 963870386419851398)) (node (lf 101717107859607) (lf 11543085084) (lf 101717107859607) (lf 101717107859607)) (node (lf 680011) (lf 112162266251316) (lf 680011) (lf 680011)) (node (lf 1135041812513849524) (lf 1071984265065775208) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 417827) (lf 1134996726899245086) (lf 1153012772662280230) (lf 417827)) (node (lf 12953559213) (lf 963857187447570462) (lf 12953559213) (lf 12953559213)) (node (lf 942181) (lf 1144031961552699470) (lf 942181) (lf 942181)) (node (lf 9445881521099197104318) (lf 101164197019656) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1597575) (lf 141304224686305) (lf 78074720927756) (lf 1597575)) (node (lf 30239724216359) (lf 138551552344104) (lf 8707908129171172032550) (lf 30239724216359)) (node (lf 17114325175) (lf 7084369466302363254814) (lf 17114325175) (lf 17114325175)) (node (lf 1990851) (lf 9372026976508780085344) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3522863) (lf 130851414065166) (lf 13624270987)) (node (lf 1062944631225090188) (lf 14362001475) (lf 9076870042139403075640) (lf 1062944631225090188)) (node (lf 127557845958792) (lf 954875276826345512) (lf 127557845958792) (lf 127557845958792)) (node (lf 15772246187) (lf 738675560972320788) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 3162467) (lf 9445795896623801139220) (lf 1204243)) (node (lf 1482805) (lf 8265006115321614434320) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 8264952088618760306734) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 70926084202545) (lf 130852286480432) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 5973155849) (lf 1135014318145765392) (lf 9445480653445977653284) (lf 5973155849)) (node (lf 4362543157) (lf 963870381587218460) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 8855401025763917086774) (lf 8389402717) (lf 8389402717)) (node (lf 1144050110474928310) (lf 9076464691784659927048) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 1152998479011119116) (lf 4630814725)) (node (lf 22542605918217) (lf 107214061289518) (lf 1153029265336860720) (lf 22542605918217)) (node (lf 140750441922748) (lf 1144001175227056158) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241445) (lf 698140414741495816) (lf 15638241445) (lf 15638241445))) (node (node (lf 112709673787525) (lf 3391803) (lf 738671705970737172) (lf 112709673787525)) (node (lf 96218744414351) (lf 16913031292) (lf 135253218738246) (lf 96218744414351)) (node (lf 12249124504285601153036) (lf 1008923970718318632) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127639757) (lf 891797948437413910) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5704687637) (lf 3285391) (lf 7969741119849947774998) (lf 5704687637)) (node (lf 134702591025317) (lf 86864103194652) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 9298077843139431333934) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753663541480) (lf 1062957274601717828) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 122608365592727) (lf 112163272884252) (lf 8707745998485074772004) (lf 122608365592727)) (node (lf 94905178124558540946620442) (lf 1135019264605519900) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338135) (lf 117660629778496) (lf 6510338135) (lf 6510338135)) (node (lf 114852675792889672658288700) (lf 8560027915313891016712) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4764803079) (lf 3162383) (lf 9002677718788222386190) (lf 4764803079)) (node (lf 57727649128457) (lf 107215269249088) (lf 1153040260453302320) (lf 57727649128457)) (node (lf 14295867589) (lf 963864884028997672) (lf 14295867589) (lf 14295867589)) (node (lf 7986798631) (lf 698139315498287116) (lf 7986798631) (lf 7986798631))) (node (node (lf 81605370723237347941498886) (lf 3162439) (lf 9932505108) (lf 81605370723237347941498886)) (node (lf 62125695688749) (lf 6715326490739862650896) (lf 140753058660456) (lf 62125695688749)) (node (lf 61028197523471) (lf 810742496161595436) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368015970476) (lf 11007123492) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 47832447049751) (lf 3219847) (lf 9076626829067826954262) (lf 47832447049751)) (node (lf 34638307581975) (lf 117653515862044) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288983) (lf 8855446057362144362542) (lf 6510288983) (lf 6510288983)) (node (lf 13724936101522781798452) (lf 16846258284) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 532509) (lf 774708756708950046) (lf 9003056033251550101540) (lf 532509)) (node (lf 9224227824150015983770) (lf 1144037459110920220) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 117661435084876) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634747998) (lf 9445480638052814864392) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13356032135) (lf 3326245) (lf 8560036925811680657422) (lf 13356032135)) (node (lf 59926672416805) (lf 1135019269370642508) (lf 9002902921859335503928) (lf 59926672416805)) (node (lf 15503777927) (lf 954862082686615592) (lf 15503777927) (lf 15503777927)) (node (lf 13282160193960349040680) (lf 698139315632504846) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9346855575561) (lf 3391829) (lf 9076680871163843870740) (lf 9346855575561)) (node (lf 62126769446929) (lf 7084324422609508073488) (lf 9003083094431732973676) (lf 62126769446929)) (node (lf 64327403610181) (lf 8265060173910305767468) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203907735783) (lf 16845684774) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5972877333) (lf 89619861569552) (lf 8707908120375079010326) (lf 5972877333)) (node (lf 135801968418967) (lf 819750793317302300) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810635) (lf 8265096207105371308084) (lf 1810635) (lf 1810635)) (node (lf 2023543) (lf 6789032397843495747592) (lf 2023543) (lf 2023543))) (node (node (lf 1466531) (lf 94568939094056) (lf 8707691956389057855526) (lf 1466531)) (node (lf 16980091053) (lf 1134993975837786142) (lf 16980091053) (lf 16980091053)) (node (lf 843843) (lf 16107044942) (lf 843843) (lf 843843)) (node (lf 70927023841377) (lf 9076626821371245559816) (lf 70927023841377) (lf 70927023841377)))))))
set_option maxRecDepth 524288 in
private def p36911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24220bbc5810af6107c3fa417382ee006c0b954698ca218a43a2867b124e25744a98786a8cf07e40258212a8cb0e8c6ba5463824a051a3bec75b17a11dde2d785690bd51b8e3be860b0eed1b7e37186090dbd51862d9881f0bdd517e4b488939296224aa2ec5eb0baa20a42f8545b8ca61a02a2cc2650571515e0c29148908b0bdc42249638572258c4b28898a8ab1a5438554538e8e1dd2a28c7130e75513e1e383c10bae071aa26c41d084208e2a25c621005551260928170a88f181c304870aa88b190c26686e2a8874a149448717250d4ca615c87a7265151060ce819121dd50fe3219354a87b257446f9400a877194c32a9206840f07c401b8285040d50e6092814ca833506480f810d210950de34a86e0a86b1d1c3bc479b8f36184c3cf5433a49a493c38b924aa66b06b499a8596a86319cc11c53a983ba4ea2a17c41526f150b60e981dd169950ae22685af0b6211b22f9c3c5079a10fa2f8c5f30af617c2463c97b077e2344463542986ce509e4ba88b192b622c2a12c66b0fd21e62a11c37b0a9d50860ee81e91765507e2eb85eaa83b07a40e981dd1689506e0f581dd17b950660838101206d4e960f593a4a82f025c06354158362031a278c4f10ea1504e470941192be2532a07c09701e550361978146a8171fa4384540983fa09b401553df80be4f7aa03c359044d501620a8438a8071984a00c44708ed4ffe223806b08f1253e49f894ea7fb0c441ef53fb878e0f6414d53f980a205229fbc1fb0cde188a9fac43510514fce3878850a7e304b429f84faa7df19bc0388234a7db022443cc87927d7257c42953e9925622964aa88a4a7cf19fc9f2c22527c71c3c49348a192ba22829f0c10d20a54f7e223847727bb022446f895d10a14f6e00d802101e54f6613582cca7af259c480c95b12014c663d29318a7ab188c3d8874d0b2d4f4e331868aa7a3101421953cf888a1162810c037007e40829e6c95d11bd4f2e2c1859509a14f260f882068f7b1e943de53c78212043c81b53c5831a06040cc90b0a78706e456e53c1859a1c329dfceaf031a05ec72b806f1d8d38fe9df8e3f02f638f29dfc18d03023a723a4c7b10e914ef613583de8e931d242cb53bb8c561a029dcc7710fa14ede0928148a76b0714212842101f103362ee84250fed0326064801101994ece2da845f09a11db63d785d90f2a1fd23b3c76d0ece188a9d8c3f10d661f020e2c1ad03891f4e3d784190baa20743fa866b07f216cc3e9869502a14eb62ea93aca75f16a43569318a75b1ebc40e93ab88321fda9d4c1d316954e9e3fe8e229b8f4e9c6e48dc30ffa371a9d3d3a71c3e200470e53a7900a202c71253a583ba07a45d753a38b721f4a41cc8030dd64bb20a8c7ad0fa21f4c3a386410c45052e0a5801302a1110e0fc80450c920cfc10c444188860f042204837801a20e441b45498a92165a240c07d0901219698889168a97256c4324481889e152c3388480a74307ec1bb8236a73f1c743278682917318b4103483b883e4d7a41ac8b9117620d441d8953125a1e242fb8680a73b18ec345539b8e8e0dec3ce431986320f7a9ccc5b509a94e5e1888386a72b00840b85393a6122ef40578b76a72304940ba47f98f5e1fe29c7c44d03f2014c015538d89de165a74dc643099211b24a8c26b053520fe41f89509d333a6c74c8596a717245446d538992be21e243fc7470f39210e421887e814706c4051477b866619243a5877aa64f4c9c47b53878d2a1c229c2c7af047219bc33987f8a70719cc11b538183f608e29bfc12b02dd4df6092816ea6f718643ba537984d60b4a9bbc5b50a3d4dd62278480a6e7113c33a8480a6e307ec33a823891af235c42ec95510b94dbe1fc843e911f223c478c97111e124e64aa8938a6db1d1c3b9536b8b6213429b4c5b307fa4d9e3d687d2a6cb257c46a49098cea08da005c00b000218bc35b84591272255446b490392e2240a424c84911ed22464b28890920f24744844847908e241a9b1c8db122a21f29b0c3f7267521b6302886d11a54d7e3d787f2a6bb002c000862b08b21a049adc8d512be24a29acc1ad036203ca9abd34926ab1a5436d4945928a1cb29a9c8ab12b6259a9a8c66b0e114d3e13582cea69b181c3cc534b8c26186438453498c0e1824384496f8cd61e624a2c96f12e225129a3c14508d6149a4a4c84912914cbe1f7932ea68b4c444b053438f4e173437587dea6830fdc21c533f81da0494077802aa67b07f40ff83dea67709ac1505339895a165a99bc7ad07fe1b5c3ea532b8f4a4caa434c96510d14cd609681c4a66711442298596a663139c29d532f8b5a1abc3e0532d8622233613583fb07bd213e98b88cc908b1e941f886af0e5a25144a3884f108a23c44b187c10ada15c2995c5ad0f7d1c4643b870f92ba220207cc70f0c221c4207bc0f7003203e2467c97b0866213642688ce913f213444f491f906a247c3025329a6461f92993c94b12ed4c9615c932392ee226e4a5889aa6430ae44a2889792e2225a98fc12500554c760d681c6a63713bc29053198e5a1f044a3931792ca258a98ac06d01e521c64b88870a62725e4439c91d10e54c464b8896e8ae315c4271530f87ea10e2986c26b26170fec14e486d92ba247a425c84b10d94c269848d01015a2c12984c0ab01662c9a983c4ab099d4c1635083d90b2d) (ReplayFast.packedGroup 6 0x22360fd8355111a0d7e8e7863306bd22363a394c90f391bce8e5862f237a123ca434093a3921bcc049478b92be248430246f98dde38a2301c88d23a2197402f84470c721a2c38a872f0e6a47348e991a30fb2096c12291b523224e840fd8237046a44bc1a882a728e614dc47289151282256437c86030f15223633291a304b609148da919106f21a4241fc83f11b51fce4ae89528de70d6c8da86f30f97464412291a28ebf146c1a087788e53063486146f38cd24e84373c181225d197e0c491c688530084065435b84b6468a049d1c906b6024c333842923a252ac8da8239232207cc02e865f060352fc42b89151112089418082a70cce468c156827b239908e68e886391dc607ec11b868b06e61cbc39a82388a8307cc02e84598cbe501a214c489238e10a48c8805d297e214c4af88d5033e46d4a0194b88853199c0fd94ab06ab46d41a9c379046d09a6222803508b5024e1ad91c9012609a48c843018e5e53048e6427b8d2a1c32134d1c104d219840f9805f088e02249ef885310b2215c4af88c9122a2484473888908f225f411282a704f647443c186050d1a1bcc8e682818e5e198c386427b8cc207cc11282a7088e531a134c3e3290d024e8e4866903f60d6c31c8ee3012646d411b868b06f20dcc397873523a208e63f991cd23a61f646694093a86a472433481fb06b6470402f84470c721a8c7708edd07c60224429885910ae257c464891511aa22344a688e7114e250c1a88239054e468ca57848f237a116c22c84fd0966168c2a091d10cba0d4c1aa93df08f212942e385310af22434489890b12ca24744b88947118a23a425f827b06020c0c21684290e520efc37381f5012609a213dc28104f60efa2a0c2a706a23b8c76f87cb239e1d7c3ce87992966150421191d30fee10b434a830104f21b723afc6190e861b7436c82790f6a0c041c9875e8f971d1ca3c879d0ee6114c22885410f96165aa57c7150e6a0c1c21691d29287470402f83e30112216446488e710a6257c46a844712860f8c33481fb0c723b8ca64823914b6123c8de845b09fa51e48e785052186061ca5e912ea8f31d1ca57879d0f3251e42a084230fed53261c18187225d531e33294b10c321d0c30286f3239a5316397870ca98751fc36c54bd8a8e4e42a57c7470f8a1dca1add1c923960d6c24491c7295e464402e94ab236a52fc429895f11aa52f424291bd088a00d422d845928fa1404a0184fd097a473c86191d120560d041b08049287244baa60c2ad2345500e2229402a97f022401a94b8a97b01740f9885310ae257c48a88d51112089c2ff865f23a212148de9403806a116ca3e85012806473c1a090c2a95f12248e38667295646d49d094aea97709cc1ef54b9890a46f29f5d3eb11a952ae2449435833e471aa01c03508b651f427e91cf0c7650d21add1cb239247041ad948692fb07cc33082268a6b19a49d0435b80be0f8c04488591192239c223835b232214d44a1d1d128e644bc33488f7a74252da408c4fd0a2e116c8de453580be0f8c0448857122a21644648943114e0d6c8c88535225e1e7c1bc818723691e7e334869183f608da29ac66903f64e841c18547236a08e43cd82a70fae468c29a91d30fd2473434787190cb21be229ac725085a0c1a1adc05f07c6022442b89151112216446488e7088e07cc330835b23a251cc113912f06a2474433081f3088e3b8c429885910ae257c46489151242239c4448479044e08942948783054e05cc302868d0d1e4734331870d0e261ccc21285dd0fe90d6e33081f300be52e4897853510ae0d6c48a83511112089a29ac08907c700d41afc48f23790d6e332866103e6111c7708edd10a6216442b94ab12be232448a8715234624844a688e712fa2224a0184792962089c11285290a6a1d0c3a3835b06be0aac15482ad0f3e18148e791cd0fae1a4439984e323a623dc3db894b0ebe204446183e3077d52e6332866103e6017c2238547296e0dec0ba887f0f3e1e7409291cf0fae1d0c86180310112214c42c94ab12be232438a91a3124225f4302868f239a1ccc8e987b708622042a5bc199236952d61558224a967111c3ce94250a52473432c8478a963111c0f98661044e11e41a885290f3952be0c4912ea95b0a9c07d54ab8cc207cc223885310b2215c4af88c9122a2484473888908f2089429482a70f3a18643a1870d0c0a1a3c8e654a9833e46d2a53c049276d5296223865d0a5611e2a51c425294317740e2549f8cfa222aa4ec5170291526e9b288e0a9332324473549786820532a4ac79b0f3a19ac9d65493922a2222442c8e5110a19eaa48c587099d523e33587e9284a1864385548d8c4e1a02a45c6190e25221648a892e800f01ec8c8807d2382198403a90770006000400280070556221411281b71116232447384790a5214ac0b9948986f64742a43c19b238d521608791a2a9070ab411254818db651fe30c8772a8fb111431984ff08b551ee3e483dea8f31e6438286228aab2cb459b86eb1679154e2a985850aa951de280845a869f0d841a7467d919224c433e547589061a0431591bca8e7197429b8478871b245442b438b87160f2c1c6434f83e60d3a442c1f30556089406e888510c3255443054718026003c0b7546f801e05c21a7c65500ce089a1a5c34f07860d2aa36c5af28d7174c2f5490980fe)) (q (ReplayFast.packedGroup 6 0x18143c3875d0d1a1bc435387d7239a472c33787310e110e0e2fd8125070508de8c880072382194c45e80e111ca245449794c92322001c9f2867b23461b9c03881fb000e1c748e6866f046e0ddc0bd912eaa0b001c39391a281c31b9ca8091d100e207ec00391c10ca6111c23c94730a5244bc1bb8237046219bc07091ccaa07001c8e08653088e1b9ca2d8929124e257c4ae88d511be11e4294856b09fa12448de803d08b5540603883529117232444554d784ba535aa7fc1f3088e220446f822708f20d442948174838f07ec1bb812527224df4118802b0bb6038c21081c687070e0c0ba54fd80864edaa7dc4ad09a952de11b94a986da0f7a1abd3e50dce001c329824b0d02249c4ae888106ae44bc037812529514f9637380070c5652da9cfc24703e64e7c15693e4914f091c45353e78cd651d2471c1f3055a1c749f34861848e468a070c2a70dce05cc0ba81b70026023c07e80eb20ee532c26f88e310c20382a3bc03d27764d6ca3b53e3849611649f18680a9f3023c00880f4a70707ec1c19382a9ef0de41d754f583f60de4339823286a707ec1a948ff92ca23faa3bc4450c5651daa79c75f237924c62238930a9e319cc1bc887ea9df1f5c3c354ed8e92165c09684faa9d701fc9b954e98252165a373c6e72345539e222845aa9c318a4340435783e619541ab4943809a250aa41c3fd07bd51d63f48796a86303fc0444fbb80f607ec1c1943092871134003865328b65234312894323951b9e7dd819b0dcd24260fd8908926314b423c48a78e4e1a0a394c1f329051b9e7dd8729114e471c7dd89310a8a1b9a498d1c729c246d44538fbb000e097c0c0912f00fa04940ba835106ee0dec8c891d103e6195402e822711162324498800704be51d2484c377121152d632a94b4a9cb01e49ba54e38c56193c38e867e914f229c8e354dd82160222453cfbb2382017c0038653088e097c453919129c246d4a6e852908f2239446f891512ba2224497885112fa0d441d694df239e0d04861803129b553767dd94dd0e51537e314945aa9bb537489794e1236a229c8c891c11f76017c003865304be19e4092849b0a2e01440a68341239e18a4a2d892712ba22044be94b506a241dc03a81748ebf1d1c323875e914f47047dd805f000e194c223825f03f653848da94df0a5211e44728915114e5374897807b06ee08dc1d782310cde109c153810f239a1c7418343538ce60d4aa6fd4e1236a3eeca6e94df225d53860cc8fbaa8171a54a0554df86ee01ec0ba81250e5153760c08fbaa9b7043c04454d98f6e389aa3ac0070ca251d233ec67d10b1535e391867e8a1f143c2cb54d58b6a148249bc95f126d534e31985050ec5217e4ae885e90af0a0c31784bd10ad228645083029dc307cc77054a980d652a2a63c819239317542f748bd831e46d22fdc183225d024e4b888bd077d001e8e48093000e01cc7dd807d0bf644ba003c0932392001c03794c7225d533620c881b087d52de24891bc800f472404994b71f7653348c891c10cc2534c00391a287c70fec1a6400780ea41dc02b8245020a52d4440895d10a202241f18007238d52d60f982452969534e3738fbaa9a3056c23c54cf8e8e1e5aa66cfbb00f61b9aa5bd4b700de44bc0c191b4a96f52dc7dd48118c721a5439786dc86ab0d5440854cb8cb2137ca0054898c321c32049c0931f7647242469488a96707ec48445278086023a291c5230afa149a436c06b10d952be1fb829aa91347040498fbb239252bca63912f0a6a464424a8493238e46f4a44808f008652660c890c2a91319840358447011a06448618125291211e4470895f11aa5264815803928fa473c1a09462a93301ac76f8111234641dc1559499075e52cc0b754c98322471aa63c495298306148e354bf82f6430aa44c5290a5652240ba54bd8c7652e639993d2a96705d42ed8417038d526633081f306a20dec11491d111165264a5254afa95e46d2a58c18f218552be24a94ab833a471aa54c97d08b20d4411c91d081bf037ca49c86111c5521e34594858c121c32a3cc63b286b1994345540787a60b32a01c68b0c4609cc37e82d29dc3089418388a19142220276ec3c5059925662098385078610e2049d4850125251e1bd817486af0d5c1134943899a11b21aac5170a320d548de494186720ec247bc54706f605ca474c3410a321de246dc34107610cbe19c832f07bd21b6a52835f08b307cc22c48578d1e1ada3e5c68f10d91bce31e84988cbf185430b802a8c070dbc1ef44cb854e03d21b0c44706c251cc4be835fa92623921adc4cb098a165a11cc54702e9024e8e4809304721f2c11c866906b646d49d0912f06be46f431791cb0c0647042fdc4890cbd0d7e247865e86ab18cc8e7430180be529211cc5fb0bea1bcc1af830106aa1bcc1af8489238e199c11c94a88bf31d2c1ef43558bea1bcc1af85fb06aa0c068c8805d06010d561af866703f60d54a55835f8bf617d48e0805f06be19a43319191239a521c1f1808910ae245444494c104490d7e8e0835f290e017c37983e3011217e48c888db234517e68e8805f0bf20f8c04488591192239ca3988f7225d0d7e1af91c091b717ec2fa8857122a222411282a7055a4734446c72f04f50d7ea43805f0bf217d41f1808910b2215c464891511ce222423c8529111a4644a58874706bd) (q (ReplayFast.packedGroup 6 0x12b40514edb9db23b6c2cb502ba05618ac01e892926ca539a861c653280141de03182ab0caa0892815c62b0cfd0d7e1af8940a043106c1c34ee3a6961e5a76fd34b27cd3a6e1558ee092fb20942204971883a25962eb931c92bf257c8d382432329257e125825d23192576337823492b74ccca76488180f622024abc7a5275d0c1e32a83069297189ca6b493f8caa4e7a499c65527c524960fd938492471ecc982491d80b252d242bc71910ad0d8603583609237111ca394915824e503245cc1f1117124463d293b0921f1eb49dc47d38fa64eb2486c5b5268d1f0e3d287c2840b07c4102420b83e2082a104c1f1041106d60d281b488af111422b445d888a11720ddc1a7037508a60f98228844307cc1104479888e11e2112c1f30449088e0f982228fc31e9c3f047e78f4e1f9a3f1c7a70fc51f7e3d387de91a31e9499747bf8f4a1efa23ac44708e91f063d287c08fcb1e9c3f2409591a2025245bc8d1116d21be468886e91f3247448d48ef923a23e2464c91d11dd210646488409153232445448599192216241ec9151079239648a88e491db252c47648ab92b622aa431c96510c520ce4b288328247259409148eb92ca23aa45fc971117d22b64b888ac921724fc4ab400d92ba0032349c9330d25181649286049187248c3024579921e15e2460c9110af122fe485857890c724342bc43bf91820efa42dc8c3077d20ce45f83be8247218c091409590b60252006c833001920f641e800c9083210400649558f8a1904a4049538c321b6a4a6c0652995250e2b1946c928301ac4be492d83f65132490c1fb27dd13c63d884f0840f18c4103491388a64fc2471c03b2041237e3d693a291ab10549a048c58f5e4eaa45ec44d1d3504c60d781308ea31ec43a8427783fa09da3f8c7af0fe11fd63d787f48fef1ebc3fb423583f608d2119c1fb046512c622884b0843707e410d421983f2086210ac1f90429085e0fc8216846307ec118446d889a11b2350c7b30d411f463d687d08f9f1eb43e747cd8f5a1f3218ec1ff063913ee22984fa842707e410941c3835a070a0e4c1ad039107060d681c08fab1eb43ea487587e64caa430c07b270514d603d85348edb107c3b640cd8f5e033222dc07f26e10e962dc933681c30f4c1e68386800f3b8c00386e71dbe21d4037845b23820384032806b20ee46440fd83a510c2468c12e88bc90c31b9c43a806f011e010c02090c32056468c08681b315b50e9622d91c101c201ac8c881fb00ca41dc373887500de3b7c7718861074a22f68da8377046203ac16282bf26fe0f7c41ac3ad07ea0eba1d2c86108b64704070806b232207ec03290770dce21d403794b1024a0e941a8823101d605ba1d2c87529620494373845b2382038443091a3085601ac8c888bd0a520234037938323a2001c3298835074a0c7c0ce814d0aca471a45ec45b2382038403290770dce2184046806b232207ec43a806f11020ddc8da818f21860494a2480e301d622ee0158615046922060fd817301d608c2430c6e710ea01bc04780412056468c0868af68f0f13bc2a6445b8dce21d422d8909117646d222dc0072322218400386e7090e46f424591c7232219540f9887500de51dc9dd90c31252249c4af895d11aa220445e91b508b6000401c822520560a9c8d182ab20ee04443c380f4917b1b9c45dc48b2955229e071802a88b721d409286e70086001c315844508b50a960929496853f0a7c1e282a490eb229c3738875238e44bc034848b2381229e3738875238e122c0704875830a44ba3c3c6e70086001c31584450042025c815803908b7116ca3e84fd292e473a2fdc07326e9146638b867a838f15e41df81c712250e0e14c83de86ab041c9e14307848e238a0f7c6950db103860f791c729321b9c07080072346091c183912f00de4704329939f239a010c09294ff12ba249c45386810d0652349dd94df23a6189438a91cb237a473c3e28695089a146c36d814d12860e0a183c007238207bc8e380e102fe062c28c8361218646d4314862b23a253cc8e741ef83de468a113c21f174507be37385fb225e001c8e08653088e4f94070824728b6249c4ae88df08f214a40f98881044a0aac83b8355218601bca7f8021054e03d4088902b036603f4113835102e606dc495895510ea0c1ca8185df03de109c1d745fb86aa52fa28cc1f30ca6111ca2d892712ba220446f94d1044d0d5e20d932c86ab468c9f280e103e6001c8e08653088e1b9c123945b124e257444088df12fa089423c8351055614a40ad9077225e01b49c8430781c246d48e08357296108de4528306838f247446240e1a32208dc861835501c21b9c03880070cf2125c2268043011e3b7ca6081c7225d038607088e5122a24bc37380072382194c7718edf27ca19eca8291d308ee0b1c8e6871d23450b1e03881fb27de19bc16082c7296d11de21b894086ab46d41aa94aa87070feca04829a86ab46d48d190c327ca1b9c03880072382194c223825d28b6249c4ae88df08f214a41aa838323a10d5600391c10ca6111c9f2825d28b6249c4ae88df08ee11e4294892d127e22ec4a9892912be253446a89210dce010c0389473225e04940ba835106aa474c21683a5063e518a1aac6e700e204940ba8351000e09749f2804308560e9418f814d09fa145c28c8355237a473c00284570e8a) (ReplayFast.packedGroup 6 0x4c4a195d35306550b562ec87f485a30b541e682d092231674ad78910ac63139c45f562d90321c0cb16562f81c20b3ab16c4230fed58ae2d985d5102a17bab0bc5b32c2d4c9637b93250fcd58a620a82ceac4f19cc11956258ff61102b11c419087158861fc8823087d057e2e884110f0a057ab0fc07704610a2e16f82650d6202cc14549019202259ab0ec4110ba21f92b0dc419102e10f2b0cc645042d58262d686af0ffa58243e0560181b6227e15c889f09c5168e1f785a30eb621bc4b69600aaab208c3e893670c82555436e561790464d9ab0ac5a90f81584e11583acab6b0b7cada561187ea56420afc15f0fce4c4e98981baa39320748e4560f80f608c2b06c6450429582e2d894c6ab0716bcac1560984ca25844b488971126252415a82890e5709043955607909606d2b02c2150c9219143ea560384ca0b7c14556018d6616a43e155ffa622571aafec5a9122157ee3ad95d4897f129425f55f98ba617ba480c9010a1157de3c787932beb1b24af9c6bd0c4557c634a95ef8c821b62ae3c5cd2b8d57b61f6875b0f7d57aeabd853aab630ffcad855e98b6217aaaf1c0bd2bc5579e2e784112b8d579637687e4abc702dc01555e181821b5cadc55df8b0e1352427c433109e1f02aeec58d09a9576e060811cabb320642f855d78baa20542f655d587da0ca43df55b18b6656c2ae9c66f046557463818423059e573e03b82d2ab9b13cc09855cb847e47b2ad8c81f2b61572640f85f0ab8f1bac3f255c58b9e036c0dd55c38536191410c55c187ee565aadfc41907ee205c21f55bd87ee56421b2c21f06c956ee25284e2ab7346d426a55b780ee00aaadac6ed128955be305956eab6701b407d55b18d9a4d9aad7c96b11f2178aad6c6cf01820a82ad5c3410dc556a603e937c928b25143f253ab8cd64eaaa2fd45f0511231e3d38785061a231aad3c3f92b21561e2109586ab4b208c71355a38b9a56862529326ab3f1bdc3f2559d8f0a3842194d35306514c9e3f2932709c5566e1a6959987a60a72acbc419103a10faacac4550266147aac9c6b317c5231e46387e6ab23105421f558f882a0b4a286c50d0b2d56363c287e2ab17161428e5589861a024aac1c5d32b05168e1f485a3016605040da558781d62592ac2c5af0bd955f625f957d0369560e2b185ecab0303ac169557f8cd208ca44fc89f11f555f6476886aaaf7241c4bc55798962165aabbc96911da12faabacbe12ae7072c6265571853609bc36c556f8c321b62ab6c413074e4c3a89dc04f04253f3e20881bb0fc6054c3bf83889f4f1acc82e4fa18c7e0852033d13b00ce01ac0348fa080cf44ec7e780671f4d44ee02d805d00be44eaab5c637006d55a631f9567808a085a98fc075263d55963308224a9071de43b983112905071e27381c6aac700dc08593eca38f01dc8e355618066042c9f69540aabf176c0e2485b8572226c42d555d8baa1fd2aadc50523a5556627188c1909223028e2c0772389555e32a8680aaab18643bc54898c265222aa9c04b042d55462a29374aa9f22241c68088aa57013ca95554d8bb64c72aa5c63f27a555263a5831c829f01240a755478c96014ca795545846a0d5c34853a180f64e82aa1c04f0c920d0c10c55418c5a00daa9fc64b00a611b2a86c089071a5432a9ec8a5060554ee32980332a7318b433e55378d3a09daa9ac6190c121de2a99c62d0c9e1c74a878036a86300bc02c94308cfb19f404455318c96146c1a1846d0182086aa97c62b2a5b539c9e785a309ce12fc47688c08e53196c394552b8c7e54a619e8218aa4f18dc9e7552589561a829f9c08927e60892a91c07b29fd54861ba83aeaa3f19d411a4293866e0a4a01bc03704fa4f222bcc9010af154763248218a7d30c0c9f48682aa3715ec2a855198cda1ceaa8bc3fb2675545606084d2aa27011403894feaa2318fc10b550fa71224a433f550d925e1a0aa85c5850bd554260d98accaa0f018c15586551dc10a4e1498212aa0b18dc9e49503a6c6539aa7fc6690c7e53ce348823504320d5c10b54ed8c960862a6bc3f7087253461e682a0a997192c10b54c980de023aa60c045042552fe9c48208a6571954126822489b322bc1b344d389a615fc26c4edf8fd23b7a265c70f09962504010932a89971984035870f09960892a5bc6cf0e75471e164866f2701229e09288a728914716164895c8a27471429691c68a1f144c287493180d224c2a5ac2910d3244b2a58c4130875037e032894d055e037aa55c311068952663398234a92f09cc311548d925219eaa40c041011d51ce28d846ca8db184436c544d8d3a44b604c82768d0b1a14896540d883210fa9f8c417087d4fbe121886c9dc719ac77148d78c5e024401c8283016a235c9e753e58abe38429f1c51d02994f0e9a493d2a777198c31c872f0d154ee631c868aa76316c42f453af883e0f7a9d5d34b0f414e8e321846ca73f01bca24538586de05d29c1c3410a394dc63369374a68f16bc28f5337884a4cbe2ee931ca65b16c4267532b86a205d2982c1430261474e31994e6a3a30aac11251cf87820e3a8e6c5870bdd472e20b81c0a38f14dc8ed51c5a26214ac89b4d239a8a057c69151c1862e04c24afc95f236e463c12391a0a37b16c426891b58b0e17aa342c52d0a5e4712341c6850bea1a0a8d1c5d7038546462ee81c8a25f)))) (q (q (ReplayFast.packedGroup 6 0xa84182825b0506319242bc1b1035a0b2407d43058016198c0858a27002a005c1e383d905420f3c8e28235000e18fc182861928050c168e28017035e06c49c7863f27ee0c147448f23097a235a182c3d50b220d4c71d400b944e005400b83c707b20a842ca858b079e160c1ea8591124624e4167800b1a06094412f825b11520c147768f7710ae3cba454c3d50b22398c73a8e6910af18fc33483531cb50c162c18595144e162c2c8892307b20f3c49c82cf0016340c128825f04b633e426b802d002a005c1e382a10506042c49a893b13c20a0c2c5859116020c147918f3512120d4c9b984890aa10c1614181ad180a2dbc38c8857127a22a4182493b9dce3cf402784bd2cbe3aba49ac9351e7a18bc42b84bd127628969c593ce926b196422382830d1e19a467e8ed51e4618fc3178857097a188c49a8a250e86247a67ec66907aa164429a835319fa18fc72dc6231c7759243a84cfd8b1611bc2c885571dae3adc77884bd0a6e33f267cc05319f1340e6818e52860b0a9c07e81cf0609340e1e383d90542289c2ca8583040f06b4023804509ae39dc4f08b6f03963012005c3d9079e24e416982a7144e0f1c15081b1035a002c71d802d1a061c641038e39008e01147358e771cc618bc18193c911474e2445142078e320a0c18188a3126e4e2442b82071ca3394402980471c81394672880451dad340e2ca85831cf2396c14180472cc9002e1ec83cf12720b3c1538a27005a002c73b8d030c624f2443d88a51cfe0c0c38c8f609cff0f641e7965105a5002e1ec83cf12720b3c1698a27078e0a842ca81af0b0606c40d6938f09ae002c71dc0fd01e5002e02781b1035e4e3c153802d001638ec73f4ead86ee51c271dc719036206bc9c7808910a621549b288a51c7539fe73c8f410506598a71dc303050639ac31789e1279d002e02d805f036206bc9c781ad1c76002c0b8816f1cfe0ddc75381931e4939fe02d800b121239fc2a28193033e3ab2005c7190d1e39840058ebc9cff1c643478e691e46002e14184bd001538ee02d805f1d623d3c764819312123cba681ce771cc63bb408587190606228c49b88571dae33e60288e9f035e06b40c9817d1daa3adc1bb816e9273340c67c89391c760f1c1ec82a1144e597473b8e7e9dd710ac1844e7f836206b462b82af01f63a0a71dce411e7e097c11a86691dcd24e667c8d0312723cfc1288253046a19a472b49399dd633e41e383d90542289c681965d0e3239dc0d881ad040e21ec4529667127203ec71d49399dd60f1c1ec82a1144e340cb2e8e770e32081c43d8939114a599c42b8cf9036206b473f80fb1d1539fe0858e77144e01440d881ad01f60f1c1ec82a11cfe044ca844eeb99f20f1c1ec82a1144e340cb2e8e771cc638e412883c707b20a840d881ad1dd6315a67cc3c707b20a845138d032cba39dc67c8e632cc2094c11d8e752ca63992b30c631008e1c64347802d2cd24f2267cc5830b2a289c02384d7078e0f641508d032cba1c643478e7719f2598431882072cd321ec49c89e10d6d599e15781030605598602396631dad33e602396611dae12f466c82ad19f23b32b30c04704a608ecb3084bd1e7a594c77c5661847618c402187190d1e00b45b786b7127a210c67c820b02763a82b2ece770b2a160c73c8eed2cc2396c02384d71e8212f462d825304765972b30ce790b2a160c1288b512cc23ac4028966589ae3d04b31c4bd18b559860d98e789a07289c1e383d9054216540d7858303624e3c02784d71a063d0473c8eb1097a0a0cb2fc1b316dd59767848f772ca719a411a4d038b0616540d881af271e135c1e383d9054239bc0d881ad05063cdc25e8cd919f203ecb2c4cf999b2162c1e782350ce61fe468186f719f122ee0fd88ba9dd70abc07d8e5c9cef3bacb298e769dd709f41418eeaacb3596415782ab1e1159662ca858b0b06164474282ad1d31595e0d881ad01f5289e5138f14acab06bc0d896549d2f08ec0034a279d2e0f1c1ec82a1035e06c4513827f0506595473154ad836206b407d9359054e03f49f94a279d2e0f1c1ec82a10b2a160ca5684d713c2289ab2ac21703f218340154a27835e06c45138a2900552786b2b8e6e93bf277c01589e1039626b24efc1ad13be072c4d554ad878e0f641509655035e06c4226938f005627fc7a6cf0709263cfe79f823b04a2391279fcecd048a3902783cf0704a6091c7664f079dce08ec7814e97878e0f641509655035e06c473b8f071d2e00ac0fc8eeb04fa08ec4ff4e97878e0f6415096551e0e39dc0d881ad089a113c79f8f4d0072198403594ad1dd609f431b823b27923a5c43b54ad8c1a085a74bc70f23a20894a568e96acab06bc0d881fb00563d742c18595089a135cb2c9654acb7543c45c56598b06165422684d704fe28a4737844d2cad5956306844d2caa0a0c5149657897a3cdab2ac2171cc5594e13f8e62aca303f49ac564fa85a593657181cb15b5243e2db83fd121d592e33a807f2a8d592619f8214ac8f1aec3638622ac8b190c320851cac87058c0b4802aac8313bc2b2851eac7f113422884ceac7b1b1435c8622ac771da43b78622ac7310742ed816b038958de30986070ef158d625084990cce4dd2b19c41d02ce0702ad7c68708f6125a9ebc5a50eb61f0c9eb8508a6a71a5c258450989ce157428453138822) (ReplayFast.packedGroup 6 0xddc118400d83e6217c3878225044203742ff815d001954ce00780faaa3f01dc07d4ae195c2072c56c55099e2a3d843948efca93b16b41f987c0a8973c7c1228f08a71706b47bec11d01ed3d4e1ec83cf05a606b4b2c938b28163df421884df1ea5502e69781e117013df678f84311ef94e2e6088d2d03b6351a984c1af0362023401581ad261226e40f689c6a613077c7b2c1cb13c53cf603f951e9def4c2456d4e679e7a3c5272ece95048e3a1271cc1af29392bce5798ef304be3c0a579c245049a3c6a506c10915ed280656581ad15ba074457949df91460c0a4eec25b1ded2646a05815091430ab44508728821300244c88e6702120404724806d1d0d2646087810d020e38e40368e5c90f706b44c08983039e264242bc60d0c1e00aa004c00910f63ddc42b89df03f64e3c79b887b0cde3c5400481af0b16160c2c881b10cf228043228045043200ac2278f4713ba097479383532742110c19e8f691d82155c7b28ea90a4a14dc2828e0493bb113c0d781ad1352277424b89e1141615940b88a0d02b23b024f0c4fd027a27847544a019cde3c544ef887b238a3a3c081885703f64e3c2ca858309a20f641e3829b2a66001c129938b140121eea2585950b06215c4ef81fb271e134478a83d9035e0f1c0d8953b1cde3d847ac871d2a12113ca8f802b054e011414d800704a633e45a88c5b10f602b4a9e5509a8963d647b0885713be07ec7378f152a760f640d783c7036206b47a38cfd1d1e03cc046820700561a443069509135226b44d2825d053607547938219074e26eaa84c1af0b1606cc7548149028e1ddcab69508aa7709e471d95339cde09f40034a11935227740e88a10a8970f641e789df0cd2215c11a82d30012160c0fd81af0b1606c40d680f3011a125401585eb28964f769ee950983be4f740d689e529730744532544b8c720f1c1e7843f28071cd434553dd835a26944e481db13754f5e09f93d685031a54140538f835e06c4226804700554e2e0468aeb95962bac0598ae4a70706b44d381cb13b53c361ec83cf1e194dce4e481cb13d9277e77e8e6f10ae3c540d785830b2206c44ef82470476090c7ac80071e4e07e49c780452a56110c0158f371d523d9429285050366270a4efc857035e06c40d689df03f20114799c02b1cb726a40e589dc93bf39bc42b8f1507b206bc1e381b1035a0a6c003827d1cb6277a500c1af036227fc500802a9cb7010c75481b316a138ee022965490af3c541ec83cf036206b47998e531e8e396c9b98f6110ae0b3c77e80fb055a045c74784df1615215e42b8f590cd24dcc1ec83cf046a38ec169537b8a6a0d4c760891b1ed14dce00488571eef4eec7ac4f759d7e05f47534eb19dda3cbca958eb09e67215c7ac8f330b1616442428f75121212241a985512c693dd62448e531e4e067c7aa4e699cd2067c7394f4585361b7a799ce531e2a3ccc79ec2451df93cce7378f151cb63ccc0048f3d277600bc7a2805d0112214438787291ec13d167a281b1035e113c0fc802b009e3a840ca84891e013d1677e802f00ba0224429885127121c3c3948eed2ad63d0279ec4851e67215c7ac4f2b84b63caa791ce651e123bec67e8e849e1b0b3cb2b4e6b805e00d47354ef18cd21a2a76ac42b08623cca73bd37b0db5398e019802f1cc50c0602f93dd060127d64e981d113e92b3621d842d14d924d607d811290af39bc33c81af0362215c9c7849b10ae394c56689351ea9215e78a8e531cb6097c5668ef11daa001caa0953310ae21f41c68e771ec13bc612f805f2ac2001a76ac25f0b2a162c2c185911db65584a99805d00b23d3c77d91c51d193a4e79a8e511dad215e12f95612a66017402c8f751e02215c7494e7f8c321b8249ac44f1cfe05f449a8ec09cff06bc0d881f90056013c7544e77805e50c4044805d00b624d475c88571d01396e0858e6e9ca3017ca9d4e3b823a4d62681c06b060d33f6048810301bf137c06f4cfb8e6219aca054cf984a65502566c19b1ca5289e02f847893c306bc027814893131a549fb493d84823b4249cc559127224ee0d785830b2205249c18146927305fc7514935835e06b42a281709247194434048d7841a0a6a42ec26104b23c3ca948ed08cfb155c29b8aa08cbf06bc0d8861f2895081e0d781b10cbd04d61588ef2816b184437040099e2a3d741e383d90542289c0048e53016a0a0c0238043026a394475281b316a208ec127825302f63be47918f3d0a6a3af209ac5830b2a011c26b828311ad02d62ca8583040e38e2004c0091cdd002e02f87230c4e097c329867c8013002408582830106289c1e383d9054216542c184d5001627847ac80530e46097c00381f12a8221dc43d88a506060a9cb2b81171d1e016405a400b8b2a160c26a810b0506020c1e383d9054204745804009944e00b4005863104a2002402f9562801300b400440b5805a2c04566898913c202a4028800d026a3aa2004c2510c6200dc43d885d02160a0cab18009016a27842428f4691af12f468048a99d5206547aa4305a7d60222005c305000e0a0c0058a27078e0f641508595035e160c2c881b1271e013c31f84d71152235cb2485251246091477c8ea11e1a12f42828cfa9247278462d48d785063bdc79182452cc522a614183c7079e0e4412d8c5b297212f421d8f45085a3162182c3c707b2)) (q (ReplayFast.packedGroup 6 0x1294a96498590ba3d7438e94e31ca2037c026804b1d25037e1b081b101960a5c003400383f63d740d781b1005a000c01a8033140213a406f898500ee00ac2268f3689d316542c585830b2206c476d84e91e6928060d88f4109d23bb24c2c1b11d1613a474141bb83763c52274c4cd060f0a5c06541bb8376029c1838f6088ab133424d430780ba21747ae81b10e3a1ca418388a1111218ac13c838d011200b40658361899a3cda0ddc0a710ba3d747798efb1e121c747288e3b1d99029e73380a7027300241ec83cf00ee0b3c78740a7814e3d7434a80091cce01d403b8e8710ba04e40dd8f4b1e063b1c1b08acf1ef106ee7438e67001201d402b800f021221740dd8889071a23940448e6b005e00c47368e611cbe38e432989311ce506ee42e8e871cce029c09c8f5d0d2a002403a8077159e06ec77d8ebf069e3d420ddc0091cce01d403b885d1dfa3b041b08f688273002403a807700ae0a9c09c8f4b1df606ec99541398012015c08481391cea3c0c017866127e504e60048057021204e20ddc00900ae0424444838d011200bc75e41399cde3bf4017954f2655029e7ae86950dca0024733807500ee3a1c02b81091e363c7c78982a701d21c0c42e800900ae3a1c733807700ea1c547a3860b014e39d47328e7d0ca64cac3a3870f1cf6249c314867e814f002473380cf1d0e015c084808310ba00bc044885310a24f34053849b1d0e020c24f8009001e042442e8f5d042e1b3ca9f85691401029e223800900ae042442e8f5d035a4fec5728add15d62bb44c28acb15f6029c2e793cb0d96117c24f8411106e115457c8aef0ab204e42d684e90a0e23f443893110376246c3f34f1f80123a1c00e801f01063d74311864309353c6e38a866b1e8e217473e802f2a1a3d6273ece611cca0d8473e4f139cce3c3e041938a9dcf162c1e783d50b221d443e287f49da318ac9e7470b8d2a1fa4398870a9ccf020c7334e8989be4f7a57acae505be2bd2006ce8f1d8239bc77e8e89005e0244155800c9d1350c475e4e878106002403c8e6790ba045c50649dd9dfa0aac747485d9eba02044ee885d04be3d6242ec08113ba2bcc7338e3b001201ec42e4e679cce3c6c12c8ed09ccf097c1288ee693bb24e4729485d81023aec78d82591da2191471d8009001e21740be8ea2826b04d4130825f1e1d04d67958f1a81034eec49c8e53010204d478f825b1e5d04d649c8f3f1c76394c040800913ba01fc74380771cce137c09a4e879e26096c7924e679d12096c74341359e7e38ec00489391ca602044ee80770212045c5964081810224e472993bb1e4e399a040c08112723cfc71d8e53001201ec03e80752776512c7b981351e26091477d4f739d0e09147424135801201d41e7807b07b20b3408484df1ee6596409a4f7382262c2a791cf231de5020679f8e3b001224e41ec83cf035a3dcc33386690cc602041678f7c93bb3ddc4ee8ef29eef09141248f0e9ee73cfc71d8009001e544431c8219003e24e472983cf07aa3dcc1c48e6707b20f3c03b823327760b4a7b9c1f90c720f542c8833f0ea257cc3454e3b809638ea79fc9391ca63cfc0034f538c72500a79fc2511e293c9e1ec83cf29ea573c1a94f199e7e3bcc768823f1c9139067068def0dd6382249ece41127a395a765c049022920fe41f94d29d7b06047304e419c823c0c11f8ee69c83093412c8ecc927b39141208e40927324f403889391dfa3c9c1218f149c77191414b8216927b3af41e78939078e10e41ec858b0b060f5400480411c76081c32f808f1a463b2c2f785eb092a159c49e8691046a0e24a3a82d29d974f749844ec59d8a073c0ed89c89d8b52e44dd4eb7835a3ada75ec3cf12720f1c21c81af036201bc00480411c763af449e81fb10c200ac227806f035e162c2c881ad02e215342b393dc9d7b01bc004804110ae081c1e78939078e10e40d7858b0b0606b40b8808f1e32123424a8d2310c217ac9dd868b0e6a3a3c7a98f1493db27944d281e713d93ade75b89e503c6269275bc1cd03b226ea4f0c9e11dc93a769ac8d238222002249dc2b109be348c608493987b20f3c2c18591127224ec036807100e601bc1668eb91d763a0475f824704760aac7638eb7277654ac2218ec909263a74765852509be3af46a1c5051a8524ee49c81af035a002402082071c763dcc249849512763b140b8816f06f63c62762cec503223a727b9c93d27423adc75d82531d8d38ee14b8e3a9e33162c2c8848d092a153249cc9391e0f003c020800890af06bc0d888569cbb06bc0d8861b0c3a00aa4f0cf7304823c0249cc9e11cba3c1c03889389e0f39744f0808f001204447838939927a125449d953d000e08ec49c8f189e0f081c1ec83cf046a0b4c0038f1504a63dda72ec9e11e0e4e3c0fd8e5c9e0f01c40038f1504763bf249ecf07127939762498f4d127b3c6c49e8ef293c3191410c8217067a0a5c004807113c2124c9df817b1d452c3672e8e86959f19ac38649e1852e002403683cf07b201c41668109067a110c2c185910a4a3c54aa093bb2cb2022c56789e11619550678a800900e24efe9df817b048e3a82a9ecf0102fe3a82a9dcead299100360068850a7db0f641e381b1018e0324025829c90bf06bc0d881fb00fe00aa2ffc637007e4fb49e442218b2a160c0d880c9018a0134267415d80f6) (q (ReplayFast.packedGroup 6 0x32a2001c003001a394a11bc06d1a4504865a981cb17dd0036090800d10ba162c2c1808b0bd63c1c0d781b1035a4e0c508802a824308dc0048f0702423d7211bcf07001a21747ae858b0b2201cc038806d00de153c11b81090243505426e84cd0242001a11bc3cf07b20b340d68ae715ba2bc40ac8ebb1d720aac74041218362031413c94150966217479b8637024106ee75b887a8123030436c400d8376024411b84911e0e3d6442e8f5d07b20f3c182800d09ba0024038806d059a0d8226ec1b109b90036045800d00110d8642e8f5d03620d8426ec29701890d86004810900da0d84573430590ba0f641e783050012042478a93fb011601c40368af5059a2b9a182c85d001a06c406384b3018a09e479b862b000e048601f84e8801b044404588570cbe397410381211e2a06b438e8f61001a396c9fb4121835e06c450b8a15005502460018e53060a024442e800901162832048c85d1eba0f641e780410122044404582cd02420d864ee8f14860b21740d781b1035a07ec11b80710012010479942378006394a0ddc003092a394a0d1c6391de104e601f8637279104860d781b11406281401540918362031402cc6cf018d000e04880031e8d00361ec83cf2781000e006823700062174227885f090a068c02c935901fa04e4090848903363cea090c44f10be06c40d7802b03f2048401a808910a64d94a5685f5279e12cc06582790bfe001a090c1211df104e602e848903363c0202cc44f046e217c09c805d00b23a1209cc3cf089e08dc42f83d9059a3c540d18e5d00063d74242866710ba531409c412183623b3409083610bfd068e0018f5d090a113c11b885f1e2a21741ec83cf00ae01e416681390cce223209cc1bb1e6e542401a954e82433b3477c8033060a549a006c85d046e3c5404880090212015c00f8f4710be01f403c800c8123000c048802f006204847358e631cbe123ca958e688243000c0488033006a048476b848f03363b92090ce3b1eb90246090809100be3c5411b885d0272068c0dd808910a24f34747894d1ec1068e7ae8e3b03f602940d781b1035a01dca07802b01fa113402f885d011221449e6885326ca068c7b08e351e6e001c32c95270c6e4f7c23c84a509ba54b209cc05f07b20f3c0d682cf027203dc07e86e682733a3c4548efc82433d749dd800281233d7400193bb00be2174084808910a21c3c4298009088e3c5400185950b16160c2c8813910aa01ec48e85f50c02196473c8e991d92558c04888370242061c758491da7be3d8426f8e8e9173020c08e485588de3c8cb2c956489d34f3c9b193c886c312cc57642379e2a003c00183d9079e22e43348361046e0b4c11a42379eba000c27488b9001e21740d881ad26b203ec07e82a7123a1cd438a802d1e8e017c4c280891daa08dc42a498580be003c0048049005a14d44c28851279a4dea4c2c08900be3dd248ec66927723d721b0c003117219a40078009002e3d7431c86950e5e0d849fb48b9917213a40078009002a005c7ae80030c72217448e800f1df600b47848f0d0cb23a140828e889173003c0048015002e3d74001863910ba22e448ec6950e5e198c311836186c21a5400a8017078e160c38489911dcd22e610e802d001e3c3474788a980ba087408286e781122144387950889d3003c00480030912012445443618db2030c36d40df8e6a2552053c13f027a2b4202dc1f9009600aa001cf59014e020c7ae81b1000600b401a803306c2037a001c00310ba016c373805700f23c542748efc8dcf016c77e805d1e2a217432a94ad09d33a3c082954f12391156082808883770414747405b814e000c227885f009206347544003814e020c7ae80031e2a016c0168035006600c422a81b101960a5c76b8e9f0c8611b428b849e81bf032c14b86e680b7020c42e8f5d0362016c06f80fd018e03144c28279052e23740dd86e681bf016c052885d1eba06c47a3805f0112214c9b29389130a032c13c8297117213a406f498589662b2a02dcf5d0d2a21740078a0100b612cc05f898526ca2b2e76883609403012c026800f014a21742ca858b0b06164413c80bd130a4d949c488b91db63b5c08784e8930b261442994da930b06c40d6805f00ba016477d8e8d059203c202dc04b00920134052885d035a032407e898510a6022402f805d00b63a9c77d8ebf03263ab4792498590ba3d749c489851d4a3a4c76b87150c5a082436e83250c823d0a4c2d38926ca217431594e709d23a9c76c87a9827e0822274c62b088a21740d1805f0ca602249ef8851279a11e456587a90f5638c40f8891e8377210c45c4003814e000c78a80fd020a3d1c7b0865310ba3d7438e81bb06c25054064802d009a012c13c8ed70c5a596a0ddc65300be029442e81a3035a00d4a71862b1252249c9b293cd279e500423c84b309ba136ca0a952f001e503c7174003814e21740d781ad037607ec78a8003130a3d3c327871d09d2538c3158929125e4d941c694e7011213f402b805b1d7e05bc1bb8f250326529c75344e990ba3d740d781b11e6a1134026802b09d2015ca9c4985814a21747ae81a30362017c32993df0112214c428838d26ca4e249e6892f08f2261471b8aeb15963d0450084cd11722bb613c80ca9597171c3158acb279d2bae71b85c7014a068c026804b1e823bb431595271597) (ReplayFast.packedGroup 6 0xb4c1678077281d57ce0128017018957b61fe87710b6e1f52af2c04709a55786aa980450689575e31d87732b9f184c34555cb87ea50126f0c6b31bc156de23d849eab6b18fc31d834aab3f2834269558d8c3218443ce556b88be4ddaab2c6410db5558e03d82d0aac307f40fd82ceaab748d48d082852069554e1a294c5042d552632286da8fcf1e143f354bb8f6652ea2b2c4ef0aca16d422f851caa8318e4345953d8c221b6a0b3c16702c200aaa9cd53100f60b32747c7b11d1d54de024804b069554c616982cd2a5f19bc3484e659cca37129c6c5b5271954b600780f4aa4f0044047550d813a54da79ad50d1c4103fe7f2908501fe40da46fc5b911be1afc79a550d9c4620046e255098e8e4d343b9550789de159429054f989ee165aa69c6090ee5532e2e4878514021574273815b2bd55326a629553068953161a286490691396e1888e5a9da30d1c3228ed0a64b173499254c39d620f7aa5cc043029152b62dc86cb0fa9024e20788970125529e03a816ea92f01b4047453b89c615dc29d42b9881e1bb415c5485882e4c72a3ac5db02d60722987c417261d51ce204840f1b49512e12b91eca8071064a0154319f9a3ed412b8fd49e7f1bec79f5403903610f29fdc58f0b02147a143c26511260a1a8e8c5dd2665469e33191d09f6f3edc8d395cb1fd13ede7db824d04b246329f9c6870e754c9e2e69326a7bf01b403882cc86670f4c199829c9e6b1eb449680cd0bba19ac79a4f419e8237129eecff323ee08fc8d8535987f60cb49ac4fb79f6e09047e553d7827a14229e5c6150c361c227bbc3fb041a3dda9e0c017005205229dfc0871fd93e2e3328f8b0f31406612d825f048a47f2726d01904a63f2209ac1351cae392412e8e4ca717102caff53859fbe3fcc1239018a6f743b40be9152a6b30a3c1ef405980b20a6a998c1c500ea4c72997c96126222802727cf111c9e097472c4f119c963c441308f1ca65701bc0b75309a7a61a2c8e8c6650ff146461e9829aa0f71dcc1a65077a8e2532283ac4fb0b2d41a6332879d1f17182c3454df98dee37e27c3c6ef1bf93e163db90b89f0701b4a7c4f7d80de05d27bcc8b106d13dde020829a9eeb01c4a4c4f7385a60b343378f6980e21a4275ec4231d793d862e48b529eb310844664f518aba4cc27a7d62708b608c403d85528387056c3c2836882d305a40e142b385660ef41b14e659cca3882492c5dd084a24927a5c313024a0d127a1c7950ff13d061d18cc69e7f1aeca9247a18cd61e8275ec7070e0a3af279dc6cf053d3cd699981509e67108c38382cf1e5f19cc7314f2b8d96237a793c5cd2b3d3c960ff8ebe9e471c0c0664f1f897a49ca78dc57b2bbd3c4e3d9826f07bd024e04982b49e1f1abc132828881df06bc18988cc81db03bc0764f0d8a8e15aa784c745107d3c1e1c48f0380f608d2780ce0f0aba381a77dc09d1d053be63b983489ce716d47394ef3ac860712776c695053924964928077265d3b9e30394849dcb0f4c1e283d91d493b6e1e983c5068d03b6076802a9db3071499a81749daf09cc75c4ed5862a1d4241fc83f15953b461a383491d9b013c10b4ec98d5e33fa763c5a90b5a2ee275fc31300553af61fd88cd267a0c54311457580e215d272fc7931cbd3aee2fd800f008e4dd424f4eb9859e3a641694eb1895612b413b4ead8b06165411084d49d4f01342504ea5a67a525c1ef4e9f80965442749c4051d253a7603b83529d3301dc3484e8b9ac23a2c6634e938806349a747c31507bd3a36226844f092d3a2e10f8da29d13182c303879c9d0f0f7c99e826f0c4539a61fd8e689d0b083c14f4e83838a4c7403a80f49d0301342364e7d804205d273dd38904091d363a686229cf32b3c49645fb894217ec24b4e7580e208c2739c45f099d39be04e82769cdb24b456780cc9cd7083414f4e69853a399e19683de9ccb202c70d4e638bba10943fc4e618e0e188a72fc78f0c45397613795249cb710741ef4e5184de1a8216bc42105ad38e62c684ce9c6f1ab4b0a4e358eaa1e2a718c26b05391bf637e87010c4538be20795b49a4716ccaf04ca9848e541a5a9c40f2bc91466327851889bb074c26e49238c52248a57dc0771d392be61f693d695eb0124a9847ab84b23942349c12b270906ae03191d083531eac34941238352048a04ac1ab0129280e2e88a029403102c5004af1807e549a385c66b0e152bbe035956495db1924b244aeb8b4a57b2568c3f92c352b2e01e955a942f16ccaeb429380960a4a508c24720ed246e034891a8c4f105c4b24335866a189a028c64700a1217e227885e941b014ca654a0587f2585a501c4110fc528062e4958c8fc3175420f87f48aeb01b4168435d90620332049d3110fca1f842ba835d012527761e6899187820a724c2c82126dd25362eb88250bdd24b62ee84250fe9247616782d3012e56da454c52b20d1223636b88de876f10948c8436b898613242cb436986d60edc1b4487b925a07120a7c0490852053a313c1272a91014602894728a33189c28c4857807e18dca73485580de4e42373c6e710aa097c126907a90ab4224122907e8dcf3e147c382471f15197e7c2823b1f05180683a907b047e3e1a2ffc15902b630922facc7705ce326a02dc1af0362016a274c641298513760e581d715b10d86a4f8224860b01d407d400d8a56))))) (q (q (q (ReplayFast.packedGroup 6 0x71499f931c9d7b1ebc75e573d8bae105c0e2565d867e5972b9dc4ab09a95ce611e91f6a7ff19849ff57379ff206147d2420b807e082ab9ad5870e195cce2da84d6ae6308f47e8572fae5e3f047fe823d1fad5cbeb9782550492465ab97d1b9047e47fab96c0710469586e00d961aae57030414f57298d62319a2f6c5850bd93bce20b8ef2ae4f208c3e8531b8b5e158c98d5683861a5a0ab92c5a115b510ce17a8432ae471b2c40987ccae430fe44108f2aaa4b1afca92490195d61d6c480569f80ee594a6f8c5c31be13b1e2cf8ec69e4f103c793431b86365a7ab8fc3d900061a8c1e382a0ae3b00cc0034fcf8ba23f3aaaac5b32aa9132e03a84ca923b558448e48c78816231a453c075114d3f9e129823b24193ef67de8fe6ae37075c0f08b3eae2b5c5406556f1889e07ecb78571983c22d32b8bc55f1a1d5c560108148ae27097412d824f1f7d006600c800f01955c467f2823f23d15c3e323846cae1b03fc08281031f015c2e00c800f01895c2633a86229d031334740570790c21532b82c259047e483213ac2750d415c0e1fe87d4ae030f2c1e08346adff04a40a456fd847609447e856f783f25bda788c24d1de9393e7278f10adf754dca0b56f9813a0f7ab71d1050366413a564c5df15914c1627993049e5b07844c04511862a144272dc1ad1cb5393e727825b04be3cb266bd6e319ad196e156865aadef07f414e56f58c8a1b82b79c6a300055bc633a964695cb2b9492656ef84fe09f482856ed9fca09248f4547f8c8251fc37056eb8c7618fc1a34ee180ba0ab4122865b8cb63b82b74c7851b7d5b9ea9f8346959313742ef941b03c22b22199c3fb06655b961fe963b0fa93f9e8d291eb047e3f9ab71d0192dc6091c12e8fccadc740647ea82431ff55b862dc84ceadbf0524aa94fd386263f4a73fc60b1cfd3f4e1eb831520e93ef6b6f8fd304763ef2b6fc251048a464ab6ec6731f7621eab6dc0bf00554c161899304adb3183c30e86e08ed71914ab340b58c0e02d20edc1d103b62eca288c76b09e11436288850cadaf190c39d56d586960d241fd82169d0f0fec7434f1f9e3e4a1ab69c3cb02615b46065811cad9f107c3fc559b87f6566ab66c1d703da07845a24e818c863a02b65c3cb07820d32a18c31306994ebe1e083449ccf0cdc73351b78f5e0c449d75195a32a5b2c8db824104b250c2b65d19504c2092ca1851b79f7209348c75195a32a46dc11e8255286146de8fe823f1ff546568db919504923efa8f6c5df03da4e940f08ad29f97191c3b94ebf87a60f141a64cd799ae47948f682611f95335e66b8fe904963f8266bc24d049248ca2adc55b1b7d2b9681b84bd24790b7657282dc95ff4cf475f83de85bb335c57f82dd18b1335e66b8c6b05de2c22572d6cb15c9531630986070ee540e681c828523493be62b08dba85bb0b6416e8ae88ab7156c6dd4afda98a3be2573c55f0ac23812572cae515fa0bb457356cb85e60b9c17c8c56ad93157c6df4e7d803239f2572c2db05c22b9257fc2e305b22bfa46fc42511bd5b1e0e58bdc856b0b6413282b4ac131bb41f79608ad8b2834b06946709a55b0e0e58c06ad832d4c9a28e36ad7f4d143e056bd87be0db416656bb8e0e1e72b5cc6490ee9408e322821a86ff0dfc1ef40f181e2529a3f3c37b07550dfe1bf87e6832b3e04826819520454f1e9e38f81021a3f92a93c06d2a4e03caa96c0112a595ade008800f01e55ad6b308f7ca84f011404740f18042006c078474da6661d342cb48df835a1ebc99e88de8fcf04ac18ec74f06390d9620587850fce509c1b256b3882610faad0c5cd0dd65682b58d323056d3bce2ed8ef2ad5f09348fb56ad8482401ab49c40b0fcd2f3609d8bcc9eff519c10980451efd4f5615891f69bc318d49e4432986523782764c67127a9387630396929bcb09941f488329bc30fb43e147bd8c26522a190d3170f7a22444198321051115ce2b987c09a2b4d240f74d119a22379468a86b11c39344668886ad1d9134466f08d10911b0ffc44656ab87fe0f7ab54c6470ef15a9e010801b01e95a9620c968ead470e5c1b35589881256223a5c74b0ee90e4e6e283931b455a8620d934ead3f13e43a8542988161f9c3c2815b28515a7621086170c3a1c24ab05655acaa368ab4dc6170c3a1c22aeac75b0b4a04fcaea4df18b9217346f85699872e0c9a3f3c5c90fcd2f3609f8bccad2f0fb471b56958eae1e2ab49c6090e25387e07c926e9bf337e470f8d629bf337e46af8d478dd6351a6fcc6ed1bf15a0e0ad9682ad23105cb47c3f7087d0e4e1c98d849e87107c7a1568d8cce188a70fcf871c3d5a2e37784e2a8eb1074a3a5689882e26121dfc8ab077d5436161950cad0f0f1421c5685827e43dab41c40b0f0a50a45005681872e368a73bc6411ced59fe32282baacfb0c5c1ef567b84d64cecb3cc29d2cef012cb3ac63f043159ce12c92328577011410c42b785760ee415b56718c761a2c3098774acdf18fc14f566d8cd23a62afdc5ad028257eab35c6070ee959a620595c6accf04ac18e566580a653b2b31c63b0ee95986009801b011d597e150829d2cbb012ca8e565b90263c8ab2ccda32caf388cb2ac7851c1d1d9620a89848ec31d942fb8760aca30f941444e618e0a3982b24c6950cde1c22b0dc00f0291585e1fe8ed10fa958569db9552abff) (ReplayFast.packedGroup 6 0x3d8c38b96b91ed63bfc3158f2904961504a3b8e5509163d5a109cb1f042639c42bc842d1ebd15e63d987ad2de910b679c84bd1a020a0c78b421380023d24aa88f5b1e722c7c71d804b28ce3d7c10b831f0c923d9c216833d1d561414565821311b2253c3b085438d5a1abc680442d80023d24aa88f5b0096085c3248f670c0e38ec7af8f390c56111458f87ad0af210b466887b10f5e17f42a18f6a8bfb248c3a28651124e17f462d89fd0d4e247a2fec6a90d66281c48f442d9ece3ce42c087ad0b1e3d5c28e84ff193e31743598cbc84d31ec43d78542842718ac565883f26ca17f4a4641939e2e1c8c33d400180023ce40c98f5b04d23d9c109842c8af33ca4181c25d1e2d084e71d86451e2e097c12e82471caa3ca477f80452a02152c1098f6b06063aaa216cf5f03263d6c2168f630e2e1a3c0008f3904d23d9c3158653088e3c5c39d825f04ba091c72a8f291dfe54047b58745155e1462216cf5f00023ce40c98f5b0c56194c78b825f04ba091c3918e551e523bfca80866f1ed64e844428ec284d33c5c12f825d1caa110c7944193800218fc78b81932a865d349fd96b91e52096c2164193963e18fc0c985791ec63c5c71d8e7119fa3a443d987ad0db21cd423787b10b12163c0fc82690cd2188c3178e9d0a6a3dac33e8ec28c5f3dc478b83c907a2246a134cf67163e18fc0c985791ec61ecc3d686d90e6a3dc478b86a31e7200041ed83d10b021ebc2c78eff059e0ab41218f292a563aac29285051aaa29043ec8268832718fc79c8001163e1ecc1ed87b107a216042c781f91ebe21647b186590d1e229431186650cd23dac77f862f1ce23c5c16782ad048a090c72a8f290326110ca958e911ece3aac29284df1a8518be0f9862f088e1ebc25e8eeb11a64f3448f93ff0f0237b2452c0172a22216479c800107b60f242c0858f05422294794952b2cba3aac2928f670a0a2a52452cf17003e0f6c1e8825b0486395477f819305a6594a42ccf5f0c7e1ecc1ed87b107920f440fc86630c46005ca8888590e663c5c1508f71114a246e5668f28914b3ce42c087ad0b1e54acb2e8eab0a4a3d9c28287b7153121663d986630f5e1c222bcc7b30f5a1cbc36c43558cde1c4a0c9c06d03250c26088948086070c7c78441938222509a000cf39061218fc181800102662c7c0fc83552e9a4fecb5c8f29032610b624a8e5486ab04cc3d987b10b021eb42c785251ece14146518cbd14161ab4311868719710c26181800102662c7c2c087ad0b1e0c2432485251eb6194c7b38505197a327c356902a86133d6c329830300021ec43d68f170e460c22181c001163e1ecc3d887ad03f23d7c32286d90e2a0c0c7ad8653061340ac27e85050ee63d9a181c7b30f6215e2134c7b30f621eb40fc863f0c46199434386d925c9000675595430b1e160448d851d09fa013c58f81f91ece18cc0008f5b0c7e54acb3a8c791ebe0c0c25e8e711e2e0c2472a805f006a09a446e8859011203f408296fb1d210c0e3d987b10f5a1ebc6528a090ad21edc3118f710d0e209a000ceab2a86163c2c0891b0a3a2c7c78b84fd085a3d7c32995431ece18cc027858907a21c8c33f8929124e24ac9b293cd114a09a477594e71caa39c4000830921860d5419e80fd022244ec98e8e9104f25c6c181856901b62fe2216d5431ece10b472a935b29bd246e7558b1f1296395402f8035143e39c448d8f5b28b624bc1c694dd1e2d246ea958c7912363d7a63cc63f0f661eb471a86d8943f550c7b387b307b61ec41e887ad03f238ec7af8f17192218fca958c9d143e188c33486631dfe0b3c7b182ad18f132763d987b10f6e3dc4ba385798d0e15e2648c46f0935252e7558f1712960cf40a5494b963e550c7b383091eae13fc65d4309885a550c0278309092a3d6a184cf291ebe0f241e887ad0ca6252c391892b114a0d5407e84390856327464886b306110d562c483d1011e01b40378e91263a0d547614eeb80725d2a216d5431ece18cc3d983c907a21eb4322876b0db2152c78b82790e2a3ca471a8f5b1dd63d8c398842c9dd7194c33f892b114a340c77f8071284e03f47754e359e523c5c1e483d10e6a10b67b8843b085915e650d86228a13139c2bc85088de31bc43758a131c6a32e248dc4bd194510b62168c9a910b221448d552980d624ca2a5c04f2a5106862a581a0955f24a4557878a963f164c2c084d11c76133a570d41b15922b8256cd3a523da2c7c0ef8ad884270f6c1e4821304321914150568d8e3a3c5a35bc68f0e2e1adaaa8c1f90c7e5a329f1c5810b1e0494aa893e2ae131ecc3d8844f2e114d6e9ad9750aea71ec43d786710a87150c3cb57518c5609a2ba1c7b30f5e5d0ab5cc7b10f5a0cfcb5c574f8e322282989c5d126255a363d987b1089e5a32ba6c7b10f5a1dcaa4fc64b0f621eb4ba44541a93e1502ba5c4bd279d5d2628a8772ae8f0f241e887ad0f5e10e441456cdad9a5b1eb638c48ae8b3bfc0358f48ae8719b438957418c0e1e5a7bdc7b30f6207e4226864b0c45252e4a594e11ef51c46330823b03561c4409c572787f25c9a9e4c27f279140b60838ca880c7018c12382ab06c12ce613f902c9147094c13f813911460c22594c37710f52c965948b390d662c92594c6b10d5e2ca2a2dc62b28b55cfe27f86330ec50d8632a83609d97010c765533f8842)) (q (ReplayFast.packedGroup 6 0x229645289e503be2692452c1d514d922863068017053e545c10c47618b661eb422884530ec106ee012801f01e606ec54589e70dda076451f95bd14bd221600f8017282a0022436d21109be41f20ddc6eb0dde06eca178a4a907f009400f80f313b227044d2883f1301217ea0c899a90b33a3430686150d1520fe37580d3213d1fce2e9854c8ec306b43b041bb934629c42288453037607642cb85d713f51f763fe8ac48cf719ec55a47db8fb629e43598a328fb71ab43578a288f97094c11d92188af315e492147bb8ba6153a3d1c4172a991e2e20a93d88f1318c49e447818b66174c2f4471184fe1c423b0c5d70b2d1d564fa93728e2f090c90546f182220a7a35bc3f729991ad613e90568d530fd4a01467d8b82270233dc6ad14f919e6210931c83ef16c4b1f41f583ea07dc41946558bce17949994651884a206c327c3f5087d18be3d785d526651176282845c8bfb0104753458f8e3a22822bcd25d0a6e452a2a0d04d000e09f4924451986e652a2281c6950d320b4a265c6070c221b7225cc13f02762d7225acc7f027a2d5222bc3f10d5e167c3e044558c821f14a29442d85065d3a1eec63504fa277c01b436184a60d821ebc5af0bd50e36220843907f2209a1b0c34f04ae48c21a7d285049e492a181ca8313d6036c52142699d8a27b2109c03f29cd071e2d9972680c7014c000885f2c9500062c785890f621ecc000844d141a192c7bd82131eae09a479481c709fa54fc78b83031eb609741a7867527ee19cc7a48f63296e3dac2a6871d00c50d3e1a78487033e39521a7ceff04ba3d24ba2886d127e3dac3358f628607000478b82691e52084c7ab8f7b2aa219943348f491ed64fbc77f41c784d23ca41098f5700023dec2c483d107ae163c0e38f5b2aa21994334854d070e062c0cb8ec3033e3aac42a8e54838f09a479482131eae071caa181971d55071e1348f2900023dec3268f67038e0c0ca7041c780023decb32831f04263d5c7b38629038e3d8c49494110ec61d147b586710ce63d2477f8d031e2d09a61098f570002599418f8f7b0c9628342c0858f067e152c7b385211d5654fc28182691eb618a40e394b7069e3c5a0e3c66d0cde19ac7a49745038e3daa1a7ce0919761c741238f630cde3bfa134c2131eae0004b32833f1ece192c2a58eab0a0616042c785211ef61ebc33186871c823d8a111c72129b1084e11182131eb5088e24780008427088c7b386290425088ea4f8000842719e41098f2900023dec3269665141a0f243d687af07ae1d4c1a484830a2e3d24a9f8491088e39547278f1700be1a044948927279a50041118f630cde19ac77f95291ed5088e33c86e50e3a52dc66686f1199d084e0008f7b0c9a5994325844d0f661ec419f821327ee088c7b38f630c5209a4b46867a84d300041118f7b042619d47a4864b0a963aac497838d0922395478b825f0062017ca6d422380023dec10986691eb5084e0008213091e3d6a109c21300023dacb32833f1ece3bfc325854b1d563c5c7bd864d0c52091caab8927125e1c3c9e6838d14220d3c7488ec30922120c72a8f492e8a00c451380890a5203f426542138002599419f80011ef619ac33286711e2e3d247b38eff1eb63d8c3148d028423030408c41c78e8a5294a09876283271e1466940638a563302002c24d0009018612f8f10800b01741b0400180021ecc1ed85930f620f742c483d10b021eb43d781f9163e3d2479c844f2aa23d6c10980051ebe191436c95f52e123b2478b864d0cda3bfc1678f6b1ec6091c15694e318f6249c23d870f18e21e141114005842609e479c80011e9255447ad862b088a113c3d9859307ba16242c081f90d4610b47b380611e5200147b1868f0e2e193c28c8929124e24dc35a8f170e760974509891f0e8a1d5c7b58c83041e3b22002c0011e9255447ad85fd042607e43d887b300023d24227866d0c46084410795511eb601847948303085a09e43418929124e3c5c00286551dfe3cf48e282a71d22041c9f440059ece3ce49b28acb1d563d6c31584450b021eb42c7806304d23d5c28e947d09fe001422b8cbd18fe1a9cb4a40639e523d6c7b38f390c5611143d68f6b0e8a018ca598eff03e624cc1ac891f26ba1a9c647406387a20f5c1c3838900fe4f8a030c0011e9255447ad842d1ece084c13c8f390c5638cc3d180631dfe52cc484835106f23b0c7b587450ca2064c7b191c51e2e3a4439180610cf6249c49787f3071a1e242978f570916395401a825f08a9064e32887450c56111434787170a3251a449489270fba1f6c49b93650f161fcc35b86b503ea00140fb8789096a12e43dd81c729cd018e0008f492aa23d6c2168f670d46084c13c8f390c5611142c0858f03e619542a082110af2018c7b1868f0e2e146449489370f161ad43a287551ed65d4c39d851d1c11018e13c95511eb618ac227858903f2064c49493651dd639c478b8723048e018c7488079012e5d0c015933f054e4f6c07e93e8832719540c945fd8e463c5a2bcc5412aa23d6c32a862b0f5e3aac5659365125219ec28c871526923d8a2a0d5511eb619540f9862b088a113c3d985930f620f742c4858103f23b242a586231ed63aac336874515961f2c7b1442d80023d24aa88f5b089e3ce43d985930f620f742c4858103f21924aa197091d92188c755864d0cda) (q (ReplayFast.packedGroup 6 0x2afc2d387c30eb6294a499c9c9138604fc49949c9827a2a524dac1010236125439f4983839607744c1494b92963d8c26f8e909297113c7a441bb82024eb43ee89b50c361834014801f002e00942f785890ba6175c0b881bb0db226fc06587db20ba447c8c281b3129526fe30a861f0f2e0fdcade843f082624ac49d41bb84d204043ee861b0c1a114422681f709a21b6c060899b03764bb24ddc0c109a11f763ee8ab4936b248c01480170ad205223eec7dd157d24ee00f86152702009407d8101089e4c0c964918b215a24ec916492b94b62b143c28aa09237007c30a93811203001cb7e9710910b1694273813f120108e620e81c4843724ac536410184722794554891b020207dc39886cf0b62185430d86a3000618bc389959107ea005c306821b110926a6306861f0eea27b248dc10113ca2aa411c88250c36185448d95bd2d4a1c4a4cfc2510476094c7ea491b923608e430d860d002e009406586e1133e04044f28aa9104a248c3a08495278e266a4cfc10113ca2aa44128923023a12543a0491b820227945548239104a186c30a83f92b225334389423994da246c11c88a513ca2aa430d86152b0e1c4a4c5c01f00124ccc1e483db00020a6a217d18f234209147dc442ba3ca090491942398202279455488190472262c217842b24a9262e9478431246108e62ea8923114a10944968239038924de1fb89a8914303aca3a4885940e001a42cc3f527e11fae1fa89b48eab46c433ed1e1048e467a33cc0eb0cf11716b5f961c8a1b0f141bb82cc84d327340e589ee8203040445293cb139209a42e28101110a216430d8615002e009428697350b5e1d842d880c727821f6c828910703662282286c4250bba07144e481ad0f5e15642288aa9137628ac287850d0b6a19f2134c5c5020222149e588590fd609a42f38937155109a63d789c926663d74b1f87db102a09a22e2d3cb110a186c30686db0b8a272408082690d464f2c0018a4a8b8b186c3068a330db904069e5875508324dbc4c5899f1552282c0808a27110a21642ac8a43142617142f18919157e4c5c22b8a36933f1d544c588850c3618340148017004a05244df86db13ae16c4065899e93af186c9e585d50f5e29824dfc61b0c2a569c3864101a79622144c58755020226b61fc940c8203186c30686db2be61ebc014801708a211340a48a2f155217544d681012666135c3ed8f5c8203186c30686db2be6007c01285b10fb6414488380f3036642740808980935b005c01481490c36183436d89c90b62267e3ed9051220e06cc4e949958c36183436d85b10fb64b9a3aac755279620745178aa88eab289c9e5881d0ea9262e9e589f50ff6207440b898b144e1d524c5c8850c36183436d8aa90dca57cc53287db131627340f289949317267c4c581e51359267e4df899f07e24c6417b899a933f267c4eb47db8fb62ae451c86b114fd27d642c89f5145e15a45544a6588a21134b9949f5944e27d42d7875493eb27d49e587af0c36298630a93330e1a0f1cac849f5a796175455485dd13e9290e5218ab910122ad24ddcf0d125922164428a2713761d52513d3cb0c3618545134a4390122afa4ddc8852796186c30a95c10e1a561c4524885910a274a450c98103d226ea442ca430c36183444286d90c2a1c340128017018e2282442d3cb148629844428a4a94c3266c0f28aa8949716cc3174a4393364f2c0f28aa90b6218bc1e395971d6d2906000829c8cf719ec55f49a98f160b1c46a450d88a21134229850f0a1a26a251fc00107b60f2414e4a338b721b6a517c1eb1e5928ae536880f156928a620c881726dd289e3868a1f81d64cda50dc3112aa5284e4f781d11399282e2d0859b138528261018006936f108c4db499f83ca267a4e4c1ad13910d863b68835087d0d3e1b0834e940f286c5298203146d27f632889fb93d20eb422045c58b8217144f349ed889a114c4f5c5b50a4927a620f85dd038a24b41bd844093cb07844e949bf8b4216744df49df894a55da4ecc00129e527263d791d0938b051c29249c187fe1b343e743bf85ca3eda193c3bf064d26de38182d2936b0e9ca5849b187ea26c211cc029003e0dec11c49a98b6e14924d1d1ad233609147e2493f927e26a44d149b186220e9c1a449a98ab216bc2db85b50b02160c228850f0cf90e1618883a708260e1233ec61b0c1a005c01289b7135219f40d989b101961b8482e81e1155a1acc517467d9392275c4da89ad0cfa24424d4c9b70c3618344d489d7136a1b844d686b3223d26a64d881e1135126de53b81e1137d26d63aa89b12d2227144e449a3934624fa4d8c75503c2077cb488a649347268c01480170292443a4d4ca2f002e009453b80cb016640924d1c61b0c1a005c01289c1135206cc4d185051456078454785b30b621b8454c8a7501963e9a4d1c9a90366005c22680252092032c2d881e1134526a630d860d089a270c4d68505031e04fc93b89b5135226ec0f689c90b6616c44eb86e1137e1acc95849a98c2a007c22683f52b220e9c4d889a90d2226dc10f9204938327044e949c583da26ea4e0c13d1386077c0e58a612d2227a24d1c13d151d24fe7b8893f2665252e4e28159134924fe0d685ef0ea924de0f68a6c92670fd44da486590ca178a495cac510022afa491c8590be2209453681df13a5246e4cd81e313a5) (ReplayFast.packedGroup 6 0x3fe40c78f9698ff06640c690f098f331e463f8181031a42d263fcc791f2e05ec7d54c798322066c0c28f8e98e306640c0915880b30fdc00a81fd03f2008c02c96f696e716c4adc4b5583f607fc81049ab93aa1abc4d54b41943e1c340664b258f0a2c0a342c5b327621b2caef45138a261a148e14a5594aa073c0ec897e94ab26e40e6898e949f29543578a4e963f2a143758ab0960f273c0558a3496070c34b5146b98d722c0c3fb857b0b0e4d9c1e286a096070f041e693670afe1a8241dc9e710752a0e3c88a8296031c0c3fc410b8cce539207fc0ff2e1a3e24085901e95ff2c945808b030d5a2c1a57dc2d313120b32014c00107b600a414d873112392b3620b9620958b16bc22f936b0ad2163428f4abf8bae290255cc42112c92ad61399524955f108407581c0955b18ec9b64a5b94b61fd2554c0e3002d2a8627b81630aa12a663c8878d0c452a56b9e8a650c4d187e135861e951f09ac9bc861f859a4cec30f829a9517175440e84190fe92a0e2ec87f094ff0ff43e84a7d8baa16cc3fa8a5b0fed29e629a8909092d29de1bb8e74852b0a3c14a83de94eb19943a7862294e3175407c4a6d848a1ca2532c0970092005a530c7712a0d297e506876b09a5296e33593670d2a05424c8c26b13224d3a529c6370a02084a525c4110ffa571a521c7af084a4cd23c3c5d30f0d29062d885ee94731e748db8796946f0134740846d0c8e1f52519c697013612c200bc017263d28be00b8ef29457005c7434a27802e5b92509c0171e49282e00b8afe82cf005c0b34a07802e3982076c01701d927d600b8ebc93df005c75249ed802e3b924f3c0171cbd279600b95f6923b005c48e405b802e016a4c4c0171311275e00b95f48dfb005c37e49d3802e590a4e6c0172c79272600b96469387005cb1d49bf802e578a453c017114d26d600b94088ecf005c3b347d3802e1f4a0a8c01702a1188e00b86228057005c01543558f661ebc1aa49a9a9320e2411849a58c7226524cdc6691ed1265639a86da889b1134b618b729317000412982471d9d261e0008ed293071ec43d686472e912606129823b1e09031e0638f5e92db00041ed8593079216043d684d11e89257e11d82511c8d252e0008ef51da608fc725493f927e252c6ab86eb1ab9252e37b86ef1c2524fe6fb8d450dda37ca49dc4ef0ac61472499c3d3078a0d12491c053141a545ca7648a58f5a1ebc4144761802e02e4b6d4655a78a3e4c0bd8fa48c5f32141cf8c9a896b12e425a455b8ab632dc2af8cb48ab715842ae8cbe889f156c227461f802e19144c4461b802e016c004460d802651ba228d2cd209a12f4952444f9b6e15746de444d83ae07845a0401f878e5bcc9b34017802e266c00f81e914d909a6075842126f1086e210958083ef176c33c41018baa1fc200bc1f7002e09a4491849502021cfc0808923126619541e8821b12ca252c30f421b903e248c2f285e7092a040430d860d08a21134088873b13164dac37041f784d207dc491801f0bce086c41489330c5d086e00f821a802f09a400f801704371d844524017889e113424d801703ef248c00f821b114900962c085890bdd005e491801f002e00942f389330caa18bc1e488290e6a047401481f7019524ce00f81ad1149187e00f861f14bd24ae20f87f68c3f07544f3421b82020334306861f0ad2175c3b08773043624fc978421b803e086a48dc54b053d22ee1f981b490bf177433d483f874e4e5a3eec5c316a51f6e84693d524dd1f0e20a934e8cf7205c46246158d260f7a215c95f0856093c129823b23f910ae215823d2895114e1278006879f0a1413e924c803f007c134c9e5155106ee7f2824f1fed05e615f8518818f0004003827f1e2d007e30d860d1246031c41288230bce179400f86db03ee1f6c7ae8f5f2665007e00f83f70202248c06385e50bce20949d68615004a05e4351800326660f44ba381bb2e7a3a0c9d0934e8377040455a8983107d05e64c581f727da00a4999401f87ee248c06385e50bce208c412861b0c1a262c06086d9005219540d683cf003e10e2014c3db1481007e0638435104a208c30d860d1246179c2f2898b01821b64080844f089a007c51f934f285e19547788afb0935007e49185671246031c00f80250202179421a88251046186c30685e71316030436c83f7275a185401480170c3e1e5c0b8817912560e9c45d82192b320e3a0bcc6150c3e1e5c30d860d0db219ec97240c782024eb44918615089e00a400f861f08a600940bc857b0b66031c0dd83f72b7a5a4421f80fb08261e640b789b50aae1f744df41bb82f216cc30681010b624eb430d86e10e7a1f744ca40c782f216c40128017018e16cc2d7860d0c3e1dcc08089230af64eb40dd801f004a56f407a885e8377040430d860d0dc21cf43ee87db127e4c020bcc7c3124606ec3b086150c1a007c00b802502f21a2c3b297212b62125407d80cb042e506408d891b130d05e608093ad0bde174c3e1892b005206ec3b0801f02f2185430f87971246113c00b844d004a126c04795a701f624ec4da826910df4b7438d92ea8f8706ec2099620837706ec4a689230f8626d44c1898103a626923e1c1010376253430d860d0052007c00b8451089a009407d95bd2b221cf437083e107ea1a8c26881471352029449989d3152a169c0da886f12da)))) (q (q (ReplayFast.packedGroup 6 0x1b340f2405980b228d41428995153a00a600a8027148e564420a80291c250a1602c8a35132a2a141428b1f135e07744c6428593260a144cb969c932b0fdc54e4993952628f20f2c3ff149a0792366c3ff0d9925fe0608f3a80b3016451a428594aa2a4c4f141e583fa07fc50e8c8280b32a741fb96f70d46000c02c8993104a1cd40f2841712fd07960fd81fd03fe07e40f283df086a10ac14241e583ca0a124c9d691132925fe0fd89f1087e1cc47b182ad1dfd01661fb96f70d46000c4ce89ad150a01644bf949d12c24c440ee89a11e4e264a4cec1fd03fe1ebc20c83de80b301644ce82eb156d25fe4bf805905d6272a641c7ad2d552c7e0fd87c31c2601643d7969a9563108c1ef4a9d952629a2542c61d0c1e07f40fc829b01225bda50eca1d14311d560fd8755146247dc1209264946308ec1299226943b28744d683af083a26e65188f65137129660fd81f9085e08ec1288fcc93e3323c06349ad9906265200fcab1003e38cc3fd880314d226b4560401f9c662a9400f8a69190627c200fd62b003e16cc3fd95f914b1007e2d987fb003d296671987fb0f5a29a45608a85153a0fe4ad38b1f267a291c20980db02be2962719ce3315612d0630e8617168138ce4078aa5100a58ac56046cd8d9a5bda4d5c1fb03fa26aa709c415191d37ce2ea87f6997b106c1c74ca9995227c40e689ce995332a4641c1ad0f5a320a65acac1100a2ac2654ca6903c6273a4d5c42313550c0eb7b8f53060532461fd8344961b079c5524abb903224b2518ca31139d2aae13286ef12c62342549c1df139d293e0ff81f907c52936b7996f6948b175c0e24a31839e27c250ac5b1283d27862ea89e0941f1754b1649ff8482391a4fbc23b04a6488a4f0c8192761276e2b385f087af0f5c2d7958a93ab0c34aea49c5900e2b024cbc1ad132d26ce2dc972293571c0c16749a785620abc8f447e58b861f924cbc7af084a4cf216dc80f156104360868a21147a0bd4522410d821a288c1748a30821b0b6c16f8a66818f031c209810d082a105c00e802702de265c0fd8a1913e2291c10f81572271265e5238a3505b228624cac99513e1156e55d855b154926560e589ce821b043406344cf83f607e48d89739247504362098a58818f04343d683c9087e187406389a5099d031e08680c71469156e3ff8ac0899f2864181c1fb03f2079478e8ed304823bd20f2c1fb03f2262c4c08ee8821b07ec00a81fd003a07fc011810d07f20f7c001800919221a8c0658a052e420794af689ff099e10e408883a7059a0074004811100061a8c2ca858b0b2206b40fd80272dc2121c248816f0a9e2654573855b06062c324cac1fb03f227849c144cf83f607e478c8a1883cb043400a8023003a07f40ff83f907be00240f280ca850b269c4ed81d1141d079600183f90b061a8c3ea860f0c421de42ca845f2dc104363078621021a26544cb8a35099e0fd421b8775149a109c00a81f90046079414280c5022226ac24a85f1142a26cc0fc8203219606448ec49ab802a008c0fc8285018a03f435181fb0e822714527813b1356272a4e2cca921d1079652686a303ca27143578ab10e82124c24a8522938b27544e285af039627dc2eb85ee899f265408686a3002a07f400e81ff00460f7c2c185950012032c2678a930d46165400e80090b06005401180cb099e29340fd81f9092628642488f4d13c206447514a938c1e0054013862103fe07e422f814920f5293600a8027028d265e4cb8a34943b07e40fd842b13ff185c307868a938b27540f08aaa932f043455d86af156225f45264285932e0a1414191ac932f40bc13f903c932b04344ca899707ea27144ff4a15996a283a4ffc60f03f618840fc8775134628624e2c1fb03f228d44e28a1927ba09fc7e48245233d27163db8aba932f10fc4cac10d03fa07fc4ca83df03f207ec78c81ad13b6269c50e89ff03a21abc5528825142926564ca8015004603f406293c6932b10dc1fa86a303f618840fc8a190856598c0fc81fb134600540118997023a032c4ca81e583ca2aea4cac015004e16d422f84cf0b1a27120f2ca9314a10436001933d021a079465e84371432187430781fb03f210ac4ca972e94c7091c7df49a39346298c8f9823f1fdd32f64e780150046265c65e96d099fb03ac1664cb583c2269a0f2c003267a0fd40f28437196a12542f88a4d954a07844e749b3949a26ca65ac003267a0fd467e8cb51469350e86b90e9048e4462681d193048e475265ac015004e051c50c8203196a07ec0fc90bf217a091c862475583f607e43aa4a4d83c2293267ec3f514a132f60e581e113e22afc5524ca9a24e446486b905f0e4e32a265ac13b139d327e8ef8247233532768dc923504fa410a0f2c1e50882286430e860f03f607e42158995237247fc11d923483cb07ec0fc81e5088218743078995002a009c0a3818f092a06748884b079fc208fc8f24a938eb62a4a191d0f5223a0c8c86341e588562862086c10d154a07944e7410d802a008c07e80c5193a2c1c0869050993b03f430e860f003a008c36d96d90b6225340799418960f005401180fd018a2c1c81d4c91802a007401180c50011323e0fe81ff07ee5bdcb7983de9907105c1fc933c94c7094411d8fda938f271c0f681e11371271e4e381df14c531fe63f8191033606747c94c7f98fe) (q (ReplayFast.packedGroup 6 0x2a3429e85c71439141e53589f3159a27442838ac6888b16b4222844b13cd141e545877f103a031c2ea89e5088a112c22389f92e7a47243bb85f102a6166454b85590ace2a8c29e813d120a23fc2834a2183ba274250ec9c51209240e412968e91fb240c47e49f393ca27ca50cc6eb264d281e5038e37152126f653989bd07e6281e3d2844b0892169445f8961156638dc53d49f18d5a52724f3c13d0a0d27960e589d093c7125408d49d7883e0a124e9c3f527f9273e4e780d501a230ea4e7cd4901a6304a4e4cf35139220344038e2c93933cd44e48dd08f971f2c68149cd851a26b2076c0ed039127263ff8dd2938f4dec7f949c58892112c43146bf8d7e00aa4e1c397073635d24dfc5b30fa90f3eb7783ce93733614703875b1c4108f611e824f23d126ae03594a52936215a4cec5d70867059c0e243e587ca10ca33dc41907f216e433d4993848a09448ce49918a5e14ac8aa494784e2028a498c0eb05a1229e8aa915f0a5645623a8c37b075913c63a884f10afa163426a953e9077190434b802a8faf094c1044015802a2a3a3e9c0151ccd19ee00a867a8ecf00544c94761802a29923aac01510751d3600a8a98850b005414246fd802a2a52366c0150ec1005e00a80168c4700545174621802a289a30ec0150e99059e00a81668c2f005450340ed802a03b2307c01513cd17e600a89e4899f00544eb4303802a1bf216dc015271d0b5e00a89d283fb00544e641fb802a27220fcc0151385079600a89be82a30054453410d802a1d9a063c0150fa5016600a8150805700543114029802a00aa013c295042d008e2fc87d0803b014c7464015802a007454e4015804e07ec50c81f90856005430b860f0d16008c39a873316aa55844c88415126228d44a39230804f07ec50c81f90856005430b860f0c421a2c39980231356558420d87988047185c30781fb143207e421580150d161cd45238023246228640fe81f907460e845348a512616031a011c0150ff6286416c8058803f08ec1299224803b005450c8617018e0fdc1818015086a27c200ac01d084e00540148a190c2e183c0fd81fd03f21a2c215875507620ebc65a82db07fa46dc2d9936712723c6200ec01f0051005601486cd018e29a450c802300521b340638015004e00740f284cf05ae0ec44878148803b0074ae480288047007401486cd018e008c3eb95c91389008e00e80291582273c50b8b0c803b00a436680c71432043424a81fb03f210ac1d781fd07620ff43a08939236e1cfc30e8617002a1eb400e80231416106c389442f836640d20f2ca1905da0792086c0290d9a2864086899d074610ba4cec0290f5a1b3406383b107fa07f41d78e5b1371263e1288fde8ab709147e441e5818e28645118059145a0b844038a21135628ea014c029153a031c1fb8a192dee1a8c42e899d03ca156a3edc25321a5197e32f824504a241ca0f2ca9d018e0fdc3ed85f1087e104c1d685690c1e0054013862103c91f6e2208a9c80532a7406383f72dee09e47778a1903f6005400e81f900b21d549ee808f150a0444014872f0fb5251e1768a68926328641d1839d14ad0b5e8768a1903f607e49ee84cf0eaa47dc8d8801d004e124c24a848d247e497c9238a5300d6198446993cd126211e4a5291530a52251c93842b9881e4ca20f2c149149d04360638a68803f32a40f280c7131e288c30e8617138e26e4ac385d71de628f40868a67143a007c4f18265263a5cd45378a5d019e0b5c99182b89de7175ca304eef83fa07e4a5780c696831abc2cf931893c720545a089b885af3c9caf38a3d13c607ec0fe80eb05ad2a9613282b8938b29a44e28aa485b70b6c5524eeb8d5e4c62774c59309a93b962d785690bd1293e3b98a4e9db30fec8db4ed38bae283c7414ecf9226165a6f9c4231be5323e6478f31047a3c2a583c0db165929662108c82885f07ec0fc842f14b22c1a764d4b32e0d1fc6ae996270fe13b1639f86950e81233e20395c705f6233a761c56728d53af61068a129d6f0e041be83de8e970cc43a54eab8f8a13a274ec6190db903c603a8e9d01e13a9e1a083ac9d4b192c2a54e9d81ea06f4b7c4e918c7618e43e64e8d867e547228bc5171d013a1e009800f02e939c61bb836d0261399e0d789bf2e3d3986b3284d29cbf334c668880119352d665ac8b3f03be2fc25acc1cb03aa2d621a7c34f000d2a3e20d826b059a08ac3d683ff151e26fc0d7967c951f0ffc3d6841b04d65c7c18c8a8e879f0f3c81b4a55881e295214ac0010529290e2ee8a428d0b207c3424a618b6e298272ec1ad1eb1117601e845c9c8f0e5cb4149ed85be27b2721c0012a4529d600094fe8fbb200c3ee4a6d80ba29b235cc8130d7107fe0ff8a748f0f158c3c34aa18bb62a82580c423160120fe209883e927716bc49d420b8c6e082a720c63b28a526861e689a09c6b0004a894a33898e28ca15dc63f057538ce3618e5c9c2700047674c8f80023bba58fc0011c852ade0008ee888af202422b4aa9a6623b62549c41b2d79024e3d3809294fb18fc7784a5b87f2555252ac2df2c11231e2e488c687ab0f547e94a4d80024d624f6c3f11e1d272e2079324935f3decaa349ad8002399a4d0c3db13d9265e20989848cf7205c52d867a932b204c7954993a9422aa499b498d89e6147a142c81514f9016651a805903cb) (ReplayFast.packedGroup 6 0x1f42812c26d04de12c2810d0a1242e0aac92a501f8ac22f42396c6ef0e5935d605e80b71ae93fe61fe876f0f9d3fbe09e8d6e8e5b1ac43964fe785ae07127efc1ed1655255e1f882df12ad3f6e0f281189fab21947934b2f87561b8c945472d85be1cb244fc26505be227a595c1e117652c2e5958b0b0dda2cba7e9c6ed1b6109d625782749f9b26b4ae54f6580063d94b8f4acf959e1c4a583cb0715c53f26022804312663dda583cb0716213f162ec876d0fe13efe79e94f506ee154a7dcc25923613ed67768006951b011c236431d863a2a327d5c25f048a489a7d3c25f04a247827d2c6fb00553e5e808917702fa443a7c9c72325cd3e3e231849a9acb37fc6b286f71c513dee3ff8f6a89eb13d42a94e2b9c56352c0698c149ef33d643454f718b8256ea776cfe71dd93dae0f08be69ecf25bc335948a8be70fdc2f94eeda3d209049254acf84de3bb22f9c5f305350c66209831885ab03e456782d4996b09ac1fb8cb48f8f1f1c36095789ecb1a8c9f640d581aa2fd27b1c9ad05353d7e17e82e31ac93d762b08cba830f061c8b54f5b8c7259ba7acc47b0cca154a7a6c57b29211c5e92487172505317e13d8c5e8497092c8f44103a11e040c8204f438bb23d0a7a2c49f093218f49e94f3fa4624a1412391fa9e77105cb1c8f39875a10e279ac60b2699098612e82611fc913d627a87989e63011c021851e98bf317c3864f2d9f76153a2ddc2a11dea1b622a4c5db035a1ebc40b8e630b76152265ad361196a0a723e5c7cb234a47ac12092569e1359e41504b9f973e5bb412d8f089e5347dc932824123613c960038f251fee08fc8fd4f2584aa5cc278bc26b07ee570c9b04f118c0e51b2787d4331e1e4b5c38e92e09e1f1c6439192d89e1b55c414f4a63810e298a785c73f1d8a1c4a531cfb7133e298c7da4f0984863f4277fc57d157a56a42a64ef58542191414d4e2b81aa034461e4dd582822e32681cd03101e20347134c299852203c403880d1c55340e6e588091ba130a661487ff10063732614cdcf10123752607cc0f1a0630a2607c0d301aa303a777c497008e127a71cc57d1c7132f665e892c9d3b09bc79f4e67828655aa173c2ff05ce0be463a4df7843e47aa6bac2d7294535b62dc86209a93166c5e84a919522314a686c5a10b362eaa681c0d11a5929661358a58997b151ca514cb58096505a58ac1af29f12a7e54f80bb0051029e0538ad702762c52654c49f093218f42364c5f84de0a82558c7af04d62ac25cfcff723f609149184b558d362d0604f84b082db05b44e1c9c31b292c3656787f682db270c586416582da05940144b0d873e35b2563d1c5154d2b0e6ba8dd10eb636ea560cedb05352af62be951a95672cc459d875b162d2a9e188838e8d871b54361802a953f2a7c014449dacea599424e4aa3891e134a076c42101d92a7e4da912e953b008427b957895371b4c3bc4a99862e320a54bc3cd266226d254ad1a71ea52a46621875b18352a3e62a87ff18a52a364da83de93ab0e5c4ea4a898dee5ac4793498f931e467a543c1eb150b078456d4a8388265a3a540c60b1d3929eeb5983ac829b006c007814c94e70c0c39e4a6f845a32f2535c45f0ad21262201c403059929a6b2286dc94cf1bbca2c46e98da61b0401546a58dd21a943964a658dde56ea52eca5d18be0bdc6604a5d85fa0bbc6864a579ef225d2529d58d159d254e30589528127024c4b04837906e360a528c46309a5293e37682b894934d1457548378eb63812302c8370c09230e5c38b9f043e2d7a3b1c763129e230a18cc7b10631247e6d08157188d21060ef8bd8888b11144204605888a1812461c445118520f6222891e906f111441e46f5888a20da301c41507ee09ac30188d4876b2ccc0ee8bd887671bb435682eb12ae1cb41da83b32641197637a87df0cba1382523c3f11681128e25184e2947b3a3c51c4a3b8ffe385a51ac5c11bed28be4048e10945b1ffc70a4a27ac3e08c403d91ca944710744ce809712c9288637b95a2850b0ffc14249d18b6225321bec37d080704ac03d8174856722b444b840305c2087c15944818ce21202222c9d103c2111250ec7fb087d1f363448740821b16dc08687cc89034dd42408a0780f20eda4fcc9bd263927ce20f878f0ff11ae637d86b893cf176c16b81c88ecf10943b349e584ca0ae24e2c6ff150524462e08910937b039c07180289333039cb194445888a2a9a446c82311191666255802a8a7b20742f845078ba657a2225c771074911262b38ec30be2111e2d98828888b11140ef89d0888b28844cc84450b32274453589f3159a189c06785d70cf2111422385592bd217c43fd882508920fcc3bb85070895112622489bc888f11144f985d714d619e431380cf2e7a054c56689d10892111c4ed87fb0a7a26f65248a890dee23f620793268a7b274453589f3159a5cf40a98445088e14f42ccc5cd150d14f64e883f314d6276c41287fb13e6175c2b395e9159a1ddc283844508971e9c0d2844b089222fc4de8961140d141e2d685a7152d111e3d381a50896111c55e8a87153e16b42e689c5120a14e2222ca6b13e65cf40a989d10896111c28385991586207454585f113b61dfc2ac8a9f088a23f429e459993a2141c2d687a513e6175c53587772e7a054c0d2844b088e2a6c540881d151617c44ed877f0ab2))) (q (ReplayFast.packedGroup 6 0xe6415988ca93eb080c8d547078f8a3b42382c6ed05d249ba310c3ff04d60a7499d84230f5e03bc107891d0e0e1c144fa85830c4146c6b1b939c9197232c9e851ad85f60ba463945338b8e5562272c53309c946962d988230bdd468616f9266a33f16a42e250c78b56431a8c5c09701f542d6ac393ad15162074335948913d21e722e8c5d12169371e1f985c91b8d454e5aa8e62a1af171cb1850c7816612fa85ac6f701b60ae2856c47109c13f9e2ed8fe6a13f033c08d45cf8b9e42b27fcc8252d213eee2d785209ef7175440c841f0fc21fdc2fc878f0f261bec3a08f5b0055183e30787e083fb1da40fe4f71920e227270cc60f0ff13086188834c983f208cad343338666597a592c3ff0da618ec3ea4adf876242d41d74a9984d6106c54c48fd894a23f249bc937285d1ade35b892c945b2b7c13b475582b60564610447390261ae4815860708e518163c7860f03fa3fe2239c6ff0ea911c623884730c0916de2db87712c2d22b6500815b22a5200e4568b2487770eec40149c180925c521ddc1ed165615241dd8a2d138241f43fd8615ad2218524e0c9c107762eb60f0909f17d128b64e083bb13fb07845f0880917cd2706516907d13fa2caa35bc79d019a1bec791892d084a06b43d787470e9e27041ef82771cde1ada4fec3bb0ff627f25c0c15b02b2307a143c20305b20a1a580c7fb2d1d28ee0ad87851ea128b61dd886520fa0784b448bb2922309c44ab48659ef6219221dc3c508751c0e51d8a2d1c310ede2ee80eb0e062c041db886105a1217e1fd8e5a877707b41dd46b79cfa0eda2cec3a729550eee0f583bb0b3a15242ef86b703c241f499b80cf1ee2244456c8bad143e16fc2af8b811752178c48b88f114ca217c5d84911a0fa152435b8f7103c22eb45b68bb50abe24445d44f71a1ae157c2a483bb0c2a07848634adfaa1a462a568c15b02b22b7a42fd65b10262e0449680cd17521b947b880cf076e3eec81046158bba109499894a3266e06b43d783f910be2b44a8686148d6f2cac1dd8549150a1adc0f0859d20fa287c99b80cf17b216fc2af85e30b7e245c4788be1171a29945e2519d808a04728cdc92d2327294c066487f90fe398a4dbc7af084603bc13583fb136e574407287d303ca235c505518bab1a398a73ccf1306ba20c473c51598f5e0fec72d826d083e0c440d68f13041e083430781671cc62b1c1db4a3d8cd628f21ddc1ed077545562098a930719454e3c295ea8387087c0e143bb950e0eec432513b83c22eda432c1e117d10eee86b88650abe07842df859d17c2178c48b8919262223c45e287a7094a1bac9a195c709c214c41dd88629a4355b469050d78a92435a893d6e91b2921964328b2aa233075c62350ed81d654e4557486583c21524432876517b2157c83e90c5218d21960f090d717d2157c0f085bf0b3a2e344328f271789435e0f08bd8a1a7022c08b50c7978a2ddc4888be6a18b2abc33c858901d610840d6878b26f2180c03d87010d2128d62df8a34a187080c1444dcd88162862677c6b11b9915262a48a8699cf339cb348cee8a9341f42ed86790a9141ce17882032351415e82b9072a17b30243598c4ea16b106c9fe4ed38e023b4a117c22f05a13c3607280e90051317e6c595fd19c530563568b4e8c5f18bc1d09464978f2ff41018c0a948f0bc493449578232046c02080ca913f1bbc16f8a468a931524401c1e1177917662048aaa8a932a1c7a78fdf100628a47ef880320fa58e42ec87a3019e177c2a481e112ae2f8c5d28bc716f210242e084a50dde227a4abcbc517c22ddc377880912ad176640d905e8a931e8c20c85d9038a058c4de83f72d4a1adc6ba8f3b041a0a6c786829f07a640943038641069a317c0a2854896ff075c60a4a8f843e47ba510c4091441200e0f088031779288610f82b49007288440181e11721200e5108a8f1fbe42d485e87a3019e58e440181e116fe2e0c85fc40b2b412c5658a8028a17b075c5108c14a16b07845c550ad85be099420684a50dde5802510ca8f1fbe07845f481e103ae2d343d180cf1442427e4018be0a13b209cb484a8f9e9e3f7c547908dad1241f2842c1eb15b52a3e7ef8a8f0f46033c0f08a211ccb3dec5f44a8f83ae31540eb8a8f210a314c0eb8c0b2bfa39944b050859fbe4214b48907c8fbf170c43287dea10b3f7c3fd81e120fa1e8c0678a2197d228845e2507d83ae5c6283dc6b12b2541ce71488091c59417e20c905d887e20d4220505790061ffc713504981c6188a2b0c5611a113a163648e849ccb4c447938c3c934f39944d39085055a41f234fc69f0961410e9068243250940ee00c81129f7f1ab43588c0c9e9f07845c64f2d9e5a1532769c6870e7d1a7e34f83de982f2f0c5c586f717c9304660886eb182d399692792110556427a6e3c7fd2d8128862078a2085670e6415943b38ffa0eca523c809148d233e40288ce804f1914013465f884a3b4a300c65f0c01340e7df8f4e954b0b7c55247d78c5a1f5a4e9c41313a5267620e899c910b15744424b2588162c92614cd031cc918ce6148dc6861301b4184445d8c6611727b1c8d504d61054b8f83f71ec52aae16f8aaa9cd328fc7344b2582b62c922c7c2470b1d228e39188a2a06b033c15c502f817a04723e7c8130d720ff481581f90afa1f3c36281fd0e9a3b52815c3fd03f2) (q (ReplayFast.packedGroup 6 0x209c9f842278f0a2e8a0e1c3bb07ea55b45e286f71e4e25dc44d822703862d9c5bc8a211749089e1fa956d081e56b406082630232033c15e822716c9070e7938975116225cc98b841708720e441dd8b5317f22dc45a881c316d52fe637b8f2712ee226c5b288c394422e8a15ac8c3056a2d7a5a9c59f082e176c3d181c52662038c0b182d70d9a047402384d30d461f041f88b7693931bbc6da49b38f0a2c623eec7dd178524360f5972491930ff43fd93f090b31fec2ef8859139115862f188c915ce15847ae87a304ca0b6481a48c98ab25a243b895ed158e243435189bd0f465c5c71793e490270e9436b88c92e5516e62c994c2821b204c49685b91366043436587470ef23a443a0490f87fa243a46fc3fd11bd2b1e9828143025a53522b2c7710ac92a860f2811c94cb24b4731873114c3579408e4a518b8617045e442d5a71a12ac16a49e781ce26f43668a508aaf0fecad6826d0d9e1a94a8a80c11d0a3a742ee84250e9a279c2ab89bd09062a8252cc6cd023905ae21294751e861e540b58ac6900f201c0f38be88df31be47014a3b84da44ba2abc9e705ae155c27b89bc921f1dc448794ad105d28b62d08d4888e75634239480d901a2f9a4fac0c10d9e39844bf49459d96518a49ac7af035a1a4c51683de91971ebc20b81ad06de0dec21b83df2a1a398a1bfc1ad0f5e1094066892d266e0dfca5144d9861a10246f284d8881b1034ae24327861a10241934739903627a2217c42f21b5174610a8e1d2c1a3e8439c432b84ca17420a0caeb0eb6050419548b787d6099446882030d5e517a2ccc27b0c0e4d52190c3ed0f4a0c82219c41d086511a6269939908d2166244ac3c3239d21a67fe818d21e90dfea86837e8dd301d49ca83048d5701f40b8443d8022003c49a4333980e35b460c428b802254ca089c08d011600a200ac28b002a22dc46540ed824a4fe200ac28b07fe1eb400a96c7035a044c135821b01d6108452c8e8f0c3e0b3407780bd03ca19bc03d86e901da0ccc2bd970282275b1c0d6801505160ffc46584172d125a4421c87fb102e03e4ab68da31bf2044c513843d0ee257b4526834d07a60c4c14d80bd14c226f43cd96571ac249b491582ab215510f65138df901f21aac44a90d5031a06447ec843d24351aae873818d03223fb492d843d8ad6023482487a282270a2c1ff88cb2d8e105c21c80152ada5a4440b87fb2d1206b43d6832f067a09b421e95ed0286051414889bd0c46044c42a91ca887b37e46d180f92c3608c44348895233210f4129825124423f6402184952436188c780443d9bf232dc6628cc907321aac21e48959b46358410f82ab087a3312434cdf901f23a2c8f846ab819e1e8c65f4399873255ecb4946a5817a39aa275c66b005511c623891ad1abe0b8466244719a5e370c1728c96802b0a2c46584710eca5b1c13581ad043603ac52c8a1f155e4d2c00a966688e3232c44a8d8508e20a2c46583ff2d0213ac79d96c689d727d42388d611b46386c7118e0f061a1bb4a1444718516232c209847110425a3a238cd611b0a27d4b6396391c36378c14588cb1c4637c4b4887fb16a625dc4a4884917ba0fac20781a50f4e25cc0fa88690dda04ec2d581b5016202a46638dfb1c1e0b9425286a5128a218c27086ab09d613b423849f5851656fc46548fda04a165a464c33f071922de36b80c1053e0e94a6b8443023921fe30393491d711e4e386887e8d6f02fc08e43998b9228ea0bbc81302ee0ff406683990dfe1ada39bd32314410fa61f482650f25043636588130d72265408683c10dfe4d7c332873685170a2c4658895ad125b1a41fcf711ea1070620e899911920702145c28b1c351f8ea3394c102250fbe640830d19110a2e46583f907de5b1c20b8a29051650140fb8aaf2ada1e6c74390ed0e0e331c71196551a2637ec17886eb24c649b49a482c1042e47d412091ae8e0f4f0c29a89308517232cb63841714520fe46a3828b087e1fec7118cc71a2635846d18dfb14424c8c79345bd89964ee221ecd4718e6332465088fd19550a2e46596c714520fbc20b83f90f5a0c4472d9639074e16dc21e87fb0e0e0a2c2dc8eb10b7a1352145cd131c460a2c6b045bd874e0c4420980bf299258540a48385003626a2205c3a706225bac3458ef10cca20fa1f7d6c711962254ad387fb07f250141c88a290cf207dc55785bd02a60fbc71196551b46102c3f1897b116e0d9c1868d8487df225455780eb07de2664464c1610d9a046244acd1311960fbc2dc83f92c0a28a407c8d851a8e27d466343ef91960fbc1fc9405075a0fbcb6380eb035a232c51483f90f5a24448aa45cf97f2072c5b043ef9a26225446585cf07de232c2e7872d882e0fe479c43ef882e58e46b083f907de2874145cdf116a625cc4bb88911292378c145872d17810fbe5ef8de707de37f22e7cc491a2635846f185cf1bf5225651488ca87df1ac414585ab0166225446484be85170fbc145488f87de1ac40598a65111e580a4fac2f113e9351e6a38f871ac5351e3768d46a357006c00796de9197232c6e24ed184e64d426b6c20317f127cea4489f2938b1b446b648cb83be2f72463d407071d1f3e1e5831587a60c5457d47938dee231a302c203191111ce0d69337084a24b40668e6f14790e6640989c50f9d05de35c881308e605dc3c986048567) (ReplayFast.packedGroup 6 0x25fc5bf80c12a2d18863d7842311ae03bc3108f0d0d461b4c3e7800311990d9618683648e0f1e14383414187d605025cdc41b2c5d173eb8d85ce88170fd42054705900a1c12456c5c9115920364068bb2973314a489349319262587a404c809274d21662d393d68f9b1b1c3e6410d90b20432573cae71e012dfe4fa96c491af02f446b4a99835e2a623ffc7ff1a3d1f9618f87e4947702ec51d47c78f5a1f1a59cc57b1dfd2a760d78a9c8cbb173432e40238f62008a587c3cf000d2b1ea3394c1023929a64618c108d6b1ad481c828316711ad68eb86b524b1299e93a92950a0a43c250ccbc71431295e08d8761023928660a08c429403306c0e88b96926b1acc677491984a60944803490fa5ae4a9c25e904e921b104450c48f985a608b44d047df9732080c5b445c18b82178a2f0d3931ded170eb908be68b4319c4a72459ba292492429692408adb45d4969852d257d0e56026811c82d705ac5c64365872a0d9222bcb0b0dee1bac5874227844e2fa2201caab1a1107e61dd907d03f2243418f87e50b360fd422b81f90bc216842cf856f0ada177c50f81f72ada100c5ed8beb115a2e92201c0eb155e07dc21081ad0ee2100c08d8ac71ef9166e0fc85a10b3e166c0f68bb48b370c7c3f291ed143e115c2ef890e88af07e418f87e50bc2166c2d0856f0ada07ac0f697251a1a287c0fb956d17a62f2c4568b9c83f309cc8f683bb063e1f9413985df2d9a287c0fb80eb08ae07043cd81f90fbe14444154457863e1f942ef82732d9a03ac5578a7308ae04560b380bf011a045222bc31f0fca177c13996cd143e07dc2e1882f0fbe243c0f684572d92178a3efc79b126a07b4893913a88af245c48c9311262e1f7c0f084568fbf33cc6738cf68cf3268435044f38e8e5aea139c31f0fca2a1c83e81f72ada2abc0758a1f1cfa054c1fa9405072219e42c385c32b2209cc08d8f7d12ae13cc0f08be917b2089c3ef8e730e620b4410e870717451f7e5d188ad09ce2f42279c55909e62b9a383ca57140109ce18f87e5150e55b420a907d21da09cc0fb8aaf1d0e287c3cd86790af6161407583f52b2250140d685df11f21c1c413840314ce0eec0f089c5042e2fa45ec82270fbe497497a91db04a62d8a533cae72bda28d4534440388063a1c73e856b0ee257b4013834d028621549c88a6720751f7e92e92f50e3a1f7a5bcca7314cd2dc61f88eea88af2ed422b8bb08b7316542dc4b6d85f20bcc6324b6b80ea558a5abc2f116090986130924b04b6401a558c2f505e22ba218ac7af084603bc1fd80c1062a5c7c558431587f609ac0608a7311ae0a8477a8315005113ce2798e6696a749540038251202129ce13880e5095a02e40514a678226046c08e80e90d990c560748314938b181c30489c48e134c1c3844a6585fa0bbc68c4a3182b22b8a33ecf29146219f225fc6ad097d28c65188f28946b117c24b45c38b8628d2530c4cd0231294e2be95dc94a30c24af24a1d943a3e9c7264a1da4ca3ee47f949a9a70a3eacb579264932b094c63149358bbe15ac57392fa90573b4c0fd87cd14e51c068b58537256908be380822e876f01c404741f981d607e41db882a8ae34e442b8440387a6100a498c2c91e5e3a6227ac4f50a9d07e61fe86cb295a1dbc3b48303156a0b4439d866903f123e6075842129d624c4166934b269219b44d048d784d60fec46b48df80fa070a3f2c1d711bd1cde20787370fc9230e46186f70dde3142461c8c3187d237e0a29718919307845a748c38dda30ea44fc5c31fa9227622d8f2c90b30ff44ca48318e26198c3a0481784da204e08c95b302391ffe0a28b7e870b26a41c247dd851e0a342694145828a3d3a3c9c2df14cd185640b86148f230fdc79d467b8c2659aa2b8c5dd084a1ebc2da88131551159662f8d76828b05142abc1e1172d14966c687ff1b1512061f88ce288d710aca608cd685ab01dcb1941c389024dc4731416b97c22f145bb889f17cd05160e185dd084a07b40d68a8729464cc40a283fb02d62cac328956d08721a4c78982d48663177421290690fba398a16ad4a3084a17749988175025a4e4474389250f5e06b41dd83310b6a165c40987931d1a469c16a43318bbe2b9c2b581e117c22e8c5b282e51bed05ae99b80e30bba10942a4816b0aae3f9c49286a50daa4c2410682d583c23ed45b24145828a2cac1fa956d266e038c21285dd2662528c74389350ece284caa94145a66e038c21285dd0f5e06b42a48fe705aa0fd42b285b5271a13bc0a2846b0b72149419884388acb15242ee867b084a19441fa816b266e033c50e81e1203e2f142e08be10dde0af444e8b77113e0b7c2b88ba485ab05ac2a485df0f2221642b2883105a921662ef8859266e033c77c81e117622ea45b68b9b05be1bbc2e0840914ce0af444e4791884a177499894a302c61b3499b80e31fce29943c8878d03f6298216ac5dd084a1ebc0d680cd125a0b5452948598ff6237c61448138b1a16d422f85248fbb469ca4345718812299a2b0c6f71fa50af647c88ef0ae2178a15acf270fb9070e0f681e1150e2ecc0e188c910b1070e5f483bb1766294420b85df03865c84409956d2e422f1437b8f2712ee226c5bb82bd019e1e8c20782b51186157c5e28f2712f223e437b8b57115a15bc2b042bd881e2a94a2c82d916c5070e1fa85df0386)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c6cc4c3f81ae364a61dc0d71b4930ce06b8db69833035c6854bd581ae2f52608c0d71b79301e06b8e0e9693035c5a44bf981ae30ca5efc0d71b552f7606b8ce097a7035c6bf4bcb81ae35ca5e0c0d71b0d2ee606b8d04976f035c67f4bb581ae33c25d7c0d7197d2eb606b8c809753035c6394b9981ae31825cac0d719112e2606b8c9696ff035c5d74b7b81ae2f7a5b0c0d717712d4606b8b94969f035c6644b4581ae2d8259ac0d719412cae06b8bc09643035c6554b0781ae34ea581c0d717112b2606b8e1a950f035c6bc4a8581ae37ea540c0d71895292606b8dc8945f035c6f34a2d81ae3892500c0d71a2d27f620795a0937701f4037849a936726cc12982591c9526ce72c82511e3925ee6688ccb1016326a476c49f11da126a4bccbb103aa2d2a48bc1df15b5241e4008be89167241c0ef88b2920f2ecc0ea8b4c9193507446448ed8ad254fa464cb2303aa2b8a460c1dd164522d65d988b3839630ba439cdd103aa077c5a7486590321db2431c011001e235c07d484da5f23b8c97d45078ace141a41cc639261120be4d082d2901f18e40f7480dab0e39b2124c7b10f6600aa057d1ef1fd6092491a40ad85ca0b8459040ab81562d440578b5a815702ac0568c5a900f108caae47e5878253423dfc0d717b90a0e64e827f0506409a3c8c4e70b97129446095ba834f087c81881b3219d036e2d487a50b96069c2528f2712e625dc4bc8863109221cc06d476598a630dc2d18c42898316b405995fd0d6612944b4896b11da212c26095950369139603c9370881b16c44dd40db8b92103437b80db09c91cde22f8e730f8a1472396c6b1184d0f96ae3897b109a0f92199c0d706651c0e5248a028c0b035c6d145df8bbe181440588011c5118166e587fd1ba5177e7138e2d100a37422e0c0d7198d167e06b8d128ac3035c624455fa65e1efa2abc0d71b090eee54084fa84e7035c139436581ae35821b0c0d72cb10ad635786ad19d909ce3028ce883db035c70341e181ae2cd20ebc0d71b8905ae06b8dae828b035c71040d99c46035e0f681e101ae2ecc0b5908520fa07dc06c814503ae2f620a2c0eb155e10543da81450bbe209c1c69591078a086c166866f274105ae83e908507761f941b0827302d627d45c680d917b22ddc5e296390dee2e8c39b8b6482d705143da85df02d509ce3da814501b2177c0eb816b904e5a440b541eb8dee0d9206bc1eb01ad07e62b0859e81af2f9c06b908d1765035e5f38bb315b6035c56d80d90776155c0fc83f9280a0eb483e82730775035e1b080d720fa1f9439640d7a0fa58e45ec8b8d01b2157c15a80d70b822f1206bc0d9028a2f1406b8a2c8c2b03049b045e397c2170e3758bc48b7f1e14612459f9a621bac69642b581b2245c98881e10569128e3778cb286c32fa40a2cfdf150e051450f907c828b28a43f28361028a28021b0c1e109461f941b0907d17b21e440b544a383c22e34543907d266e033c06c83bb0b863dac44281e10abe1854060859f0b7e03642f18bd1178a245c37788f1094518560f0836102d5128e25193b286c3206c20c83610e7241721b0c81b0832036456481d722320d84220456f9c562c1a2a4c1fb09a9089e1138bd88a7726cc59e452580de05c206cc1eb150a03642b78bac83a3105caaf410d8f4e1e9471640d983a204343fd853b0ade1494b90854901b115be08687fb088204340e887fb0a7603643b683ac8a7758443f240d981b2360a0e8c1d12c4a04320e8c31f03a20eb45d6853b021a03643fd876d0c2a446229dc7fb20ae1db406c8a2f01b238520e8c31f021a1fec29d8549075a5c844fa8b7f2c721db40e88e648a77043406c853b211a1c0a29dc10d063e03641d687392231079e11d8cc2821b14ec595880f021a079c5f040d98ade03645d6456f8ade036429489fd0c2a41f22b7c56f101e2caa2b7c0d90ade077c5f0456f9b9603662b780d90eca036443287fb1e4641f206cc56f01b241f41dd97210e72219206cd07d0ade0eecb9081450abe16fc3fd81e11cca2e8c5e28b8d125a033499b815b08121dfc37280cf01b22c0a0e8c1d1000e2ff4605820318351f7e8959129048e44ca2dac2d9043e46322b7c10d0a77201c5954445857a3fba0edcb991ba504360ed810c857b04ec09f8baa821b0af422281e7169a04341dd4445857a079c40642bd83c22d141dd810d1019036645988b51092241c29d40d783ae03e42e181ed03c2177c06b8beb104e20e206bc3bb0b6a13f40eb80f90b8605140f087e50abe16fc7a786ef105e0fe422f92a9113e581400381f110ae00fc46e87df056a3f544b989790ade0af406780d901ae472c2228153061e04dc09147df8fbe2dea417c1d70bbe2edc4178838913f1b5ca8a45c383c2075c5f04571948613ea2abc0c10dae0ffc99d427381d607020ebc5710aae0eec0eb81e10b86167c1dd85df2d9a2d0c13987e48b87177c46497212d99155e1dd8571028a1b4c0fc85568ae30eec44f85c3110a41f40f085291fbe15c45e8489f83ae5c640f083bb1752227c07581c11745227e2e181e1113d2ea67238be8913f167c2af8be9171a227c5e248c983ae23222e1c1e10776170c7ef427384e603047b14571903611045ce94a30e72033449685710dfe4e6a5cec0e7239629a6037811a9393230c5348c1292ff15844e446d38d9e) (ReplayFast.packedGroup 6 0x32ac68b8faf030a405268bc181033644c411f8259227e45e431e8ef09a27049c655c9c903aa25fc6554127824e06740c1917a824f4a4c0c2915a80a3014409393052dcd344629093a3137d343e2be950a9a1b301464d4c2187f63082685c34d06220eba682c3af1db20ec24c8c991250133fe20f8e1899e314ac296918099df1454b874cdd874622d2655ccab176125e64bc8cab83be072c6164c35986a100a647c3a3073a36525d3c1d5174d30c63aa8157186130d60ef8226980b0e8c1cd8c8c868b0ebc1a24ba783962e9a4efc6ad13be27c25e7cd4b0dd635a25c7cb8f1a821bbc6ed4b8f8dda1bac69b41cf97b236fc0e78c4692ff07e44bf8d3496e326f48d148fd8b5a17121ecc3d911f915fe2bf91cc8b7715fc8da44af9d6e583a051c26d016e028c25785ba961b072c5f04af38baa0f34135826f161a5572552c1d518992a266c4813f179d29fe41187ea94ab16cc53f45c98b922ed41748c80949f00540a242b9a66e038c21282b91fcd27f63fd801513d230a247fc7fb125a1db438a8a1f23251db63d285dd084a1fec3fb86e50f5e00540d687150eda30a43df8605143e5a443d181a507e60d942cf80cf2a1a0b7c132840910b60c2c18683df07ea155a286caaf01d6105c00a838d904e0e34286843e90b3209c38a8cab0f2303e4976470588420054413864e8b9749bc2e485ca8df30ba40ef8b028b97320450087051769172616f82f52815169e319882d08e249ba223c6ed0df1100e89381db1b810f962f884470bd50ef62e395ba821b32741f240938c4e038c0738acd2e7a169cac387150126058c7618567022616c429e80f91542033c38a86df021a0ef43778af30b9a30146f643bd9c02380c5e28d0714aa32ba15cc3f70d4a3cea086c715186a347468389fd1a01024e38a90b50c4e038c07380cf2e7a2b3420b85a72b0e06b438a80f919ee04342d88abf142a1fec2e586ed057203041fb8439023a0e443498113011a12440b0812509a2134c1d685930d462934505834d04c61d4c1de84031c2a2f646618da107e652741728092880717247b08a4f12e60b9447f885916c90ef67028def1976367417283bc8573103c3c882b917a237bc2018e0a8f231e445ec42b99ec225cc4bb931711362a9468d82b915d6338a15ccf6112ee226c55286ed18ca0b9415c47919c2a37d45558d0e857317241cc89e5057233ac6838263074e2a244e9821d191d172e38a8e2d1c2e1be45f48e0d0b5a04f44428d8d19a60b942e58b711a39172e060811d2ada2154873410d821a1c545c796910ff6172c7168e170df2380c5f48ded1c1a16a42e381a50f21172e376840f19ba172c7b095a112e637ac6ee931715d635dcab683991b3533766fa95a11bbd2e3e5c78e171bea17345794c058d6246825c7c5cb0b8e2bce5798be91bda223c68e4af3881e2bcc6f58bbd1a021ff45554af3881e56843fe8c05111e2f9a2e5ce011c062f146e38dd88b4f33dcac38d531872169c55f96912b0e172c5798cf1171a34f425285a5027a0fcc66e80b32af9169e2e587a51872189c06795870ff620745c78cf119de33fc2d285a71a822e4469584a513e20694b1c896121ae35722d3d5871872189c06787fb103a2e3c6788cef0b4e3564b1c8d2899ff561c61c8627019e1fec40e8b8f19e233bc6aa8d250b4e58e46a74cef9ad242fc69e4b8f8b6230e440e95871ad2169c7618d588b9730e456695871acd169e3d38c390c4e033cac385c9159a33bc2738cff0ff61ff455f8d4d171e34fc37581a50b4e172a67fccef09ce15744568c39159a561c6b38d29110a348267bc5d70eed33beac38d52987330e4ac38cee99e3561c6a54cef83be2e3266cc4e7115930e6ac38d32986b3464602cd1d0ffa346a5dfc59f0406155a5ddcb6f0bf52dd673985870eed2dbe303953c95e71abc3568cd895c3313462986ad186d1c269c387088b9f2dbc3578bbe8ac73efc60286af187108de85e8c34828f2dd483d8bba821305640ad8c22800b06bc1e381ad082a001478680e9046e002421c8049009a38fc0b88ea9294e0e9c1bb8af3096a160c2c881ad0a3e158c2e74005878e105421c80030d460f641e381091eca5c7c14e83092cba186c03a8077000a0cf471f4005ae3e030c00186a307b20f1c14e81af0b220a9cb3d96650432051c57989eb0c4a12d40018ea11d463abc71e8723000904260d881ad01e6000c35183c72e162b845028cef0212000c3518ead15fd2b860d68ae095e73c64579800f0c3533be41295908443002430d83d9078e000c351829d04412bce78c967515e6395c72282471c91265e4cb83ac86530e5c186875b065133b6872818d1fd533a610f8364877b1e1437b89cb077a50a2673c79b1ffd33867f8818122a1336e805818122e121a64348199031e3e62664c30d02765a62663cf27150933161fd83df14163af405e83c323212f3606086cf09a514262ea942b0bd5031e1fe87d10ea657e46e58e091bfe031c5668be1034a169c09e81cb188a30d462885c7094a1e9c28440d781ae2f3265fc0d72d8d32de06b8df89957035c6a343ef81ae0fba238c0d708e1005606b80149373035c4dc4ca181ae34421c9c0d70725327606b8f40992f035ca394c8981ae3a4a640c0d719b531ce06b8dd698c3035c6f14c5f81ae349a5d0c0d71741312e06b8d6a9893)) (q (ReplayFast.packedGroup 6 0x169eac385a716ee319c63488fd17d9169eac385a70b922ffc59f8bf306df0dbc5fa45c9ac3a25cc47593170b92527471b8b5a8b9332945b390c71961169e5b48ca719aa0dbc659447388e6169c8d4825d23b9169e12b824f24c115cea0283f72ada106c1e1838705921f8c238c4710b8111ce91a929904a646e2238cbbf000d038616080e0864704ec19144698e621b7a227c41b118d11160868a80885f1a5405a8712871b2cdc1c68b22880f2c740ef8ad6857b111415e8b92880b48c40c790de87e304ec09f8bd087cf362409d8a88877b077c4604393964e07745de438d900a2cf2053c6e30296029c55990f680471f449b3802315350d7609e8bd2856f00540f042b38f4e1e94516416b931e47da08ac6d10d7d04360d38115021a00540b59337056505ae0d3810d06ae502c0b586ef022a2ed42e480150e2a033c1ae8c11056e171c31989e514910d760d3810d06ae502c08a8bb5149e005438a8c292c722dfc2ec8c3e856f528c1ab81a716fe0d5c0d3816b1822171c0a980cf021a502c08a8bb5002a1c544478bdf056e1fec4fe892d019a39b461f877f0b321a6c2048e730f2620fc61942b7819e069c08683572816293c08a8bb511a225844b488971126252415b8b8886af077c3df42b38e2a20b43198cb701f2172a08ac1a7002a1c5408a810d196e03e42d34115949e043408a82b306ae32240d38c9d0df23b1c40583e7109e1ab40ef8b6086af0acc2128115021a293c0d38015035a1c541ab83fb062239e21abc1df10160f9c7638b0316c22d4417484050d5a0e7c42742b38566069c00a871506ba045400a87151e22043413d42b3834e04545ef82b3014a2dfc1ab8a4f0b52069c38a89fd13be05aa1abc1a7021a502c61f892506ae087c5c44357834e293c08a8bdf0d5a043438a847123dd0ace52781a7022a2f7c356810d28161c5414f82b3034e0434a0583570dde05aa1abca4f034e2f2c1f6829f040204545ef80150e2a0d5c61f8b7f199222ac4b38c2913e10d5e52781a7022a2f7c38a89fd2d2e258447881a7266e58e40b580cf077a3042159d159171211c461f8925151d045608681a70e2a11c40d380150e2a30a40d3810d022a502c0b586ef002a1c54159882d1c3d0ace060811901c604540d3816b149e2dfc1f985ad021a1094a5183570d465cac15c82b31fce1a940278393075210ba1abc1a7021a502c3779319149d0acea5182b3057305844f342b38182502c61f8925023a545422f84911712113c6fb411583be030408c80e3019e043437c8a4f10160f9c581811d011a04545a294a302a6059c1598ba0821b287c0868a4f03be04564678b44821b04340d380150e2a287c319842101d6293c5248bb504d62dfc08a8c3f02d659a44b9931713e22f7c06090d32a6104560d3810d176a2e244508c1104d210841358cfd0cde293c5bf85ad002a1c5450f8633105a06b40b5934926964e1c124835717960e84442813b186604545ef86ad13be4a7488f80a5123504560608468821b069c00a8715143e18cc0758a4f155e0434524816b057230fc5bf836f17be29cc08a42b9949e069cb348973262e23445bf410d943e077c5bd81df143e069c00a87150c662cac203810c834f00540a281a70e2a0e3407c8cb710120ae400a882724de0bc416f8ba8871b0e340d38417002a1c54190438d834e0e34395876c871b069c38a81f70e0a0fc41c68b7b16a22f547238ba0871b0fc438a81a70e0a0ae454288d1071a25845e0938b18950fc60d38808871b1abc1f8827911a225844b4931111260dbc1c69669145e5b145048b4e871b30ecae383b91a4a2e521b7c5ad0166277a190c0eb071a2aba15cc1a70e2a167c00a909c834f170499b94a30bba105c0d3836f06420fdc21c82b90ea2398a15cc417034e1774a51933706de0c8415c8473143e1c5477393d30ae60864025919c877f438c0c68fe886df21848e287f886430dbc15c847305ca4cdc07194a3002a1c54190816113ce044c65080ae86df0dbca51933711960c86190859e86df069c4fd42b9943e005438a82b92d22166406642b9834e528c50f85dd082e005438a82b912a62dbc2cc960d1e06398c1b7883908550dbe99b94a3086e232c79d879c8573069c239933701c6105c2ee94a3143e06b41fb843902ba2a541d6816106de0a5408983be834f11cc172933701c6033c20b85dd26621ebc00a81ad2ada0c842cf9691198a1fec13181a70d461efc0a28a850c0a5274377840912c5069e20b83f50bba287ca51933708e655b449283210b3e10e41729331035a1c5415c8331272215cc4e687bf034e18122b9c6f1077d11ce50f83648643287c1b28a4f266e033c23988ff150a0b7c19084091742312c45b8b9486431abc1f8826505be2aac3c98b5111324c5c2b9832088e70c7c23987be8edb1c543da88588e571fec38a88090eda466a239c279143e155c1fa872b0ff61db4239892c8e572a1450f9337019e1704468896112d2225c449894906ca0ade17886af0dde0adc39589ec9a4b0bc4861417d9a4a08fc8a0817d21a9349689a817d219134864058dea9a3f0e8c6e54189a2ae3fdc0c4928298eb1a6c26a4c27800e5c14b568fd0919f0e8c0ef83e71656233c5bd44a38dda128a5d3cc75195a1bdc6674b8f971e37a24bfcba7168e077c61341f992fe07e46e74d1796b2) (q (ReplayFast.packedGroup 6 0xc2c41284152c4205041f08a730a1e010c9ef8029028604a45ba8e770c2a15a428e461596de50fc75c450f8ad2143a2e5d2e50ab74bac38c92528a1f0f8408d80e9023a1b340948143082a16bc18588252c422dd4a228e770a390f861f084152c420c2c41286df103a1fec0a08119019e21fc766811d00863c340a18569075a0fc4286cd19090334046838ceb217e34721f8c6b5033a0a0a1f0c4150282012400c80cb01ca54c21e3c48119a10ee61f88ce286e330c43aa8d96861710540a0905c84371c543cd822716ee4b9483d85ce83db31543fe8c5282831054ab681410772588418581ed0ff6110421f837906f60dc41e283c707920b341f0821b0b0a174c2e585f10a1a15a40a5450d81ca561c098856907e212e408983ea84370b3416787fb2b0e29045aa821b0bde16bc37183f1221612e654881cb089b1df45f343eba17206047ce43e1882a0ee40f687fb087e0f140a0844106f20b3407282cf07920f1c1b8837b2b7a0c2cb10956d141e17545208b5504360f848e48ac70afa04c4089890087c31fec2ea8a410dbe17248e4857d0b5e04c425c811306df42dc0c08f988437052c287958483db0ee420a96212b0e0504ab6821b103a1e5450795c10baa1104520837906f61b7c0f683e106de17240e5918502b22d7a1b7cbfb17e62fb41b78b3e87c3570440e855b298219f424a853c83db1b7c0f68c4f181a2ffc2b18a4684370ee420a96212b0e0f8410d814107720f84ac3877f07d6113428644698c165d02226c1cb07c10fae18583e107d605041dc95870efe1134319839108d256f40e58a18889b0ee41f09587089a55ca1f0c30b07721054b10958702821dfc5f38b4d17d2280c4b9931715d62f441f0844d17c10f861dc84152c422f9cab6871507c1143662a850d082a0ee4b10958718a61c54468949d18161a8c30a8ae08a1b561c4b093110a1918ce220897d2b4a38a462687031c1117660a58c7e8b9719eca6745a7859a3b44168450da68630f2185c30b2ada2e5a185c3b92b0e55b418544c1849227ba226c5cb077332fc199c333028210542d39687155e218467e43338f7e0ccc28683b88667287c65f43238aae0e842e043219c26261c1228b1e8283050400a83210289086e0e58c528283050420a96212b0e314c0f6c1cb17cd0506ab68333028207b435185ad07e6561c2b485f10ff61f044b5884b043602940da81cb0276306a10dc5690be220943bb85870b0a16bc20a9621023a4ecc7988f170dbd07b6ab6821b066605042d783f3082a5884ac38b750eee15a42c285f106461fec412843703da4cec563844d1bfe34642608de883db15a42f884370eee174c2c585890b0a2dd42d7956d03da58d408d9665009a025c71880ca83db3cc4088893703da032a226c1cb08990c8e0748a690645172e41285c28b8b16cc00a45c38ad217c22b9c1cb18a90c8610d83330ae60c841dc85a781d6169c86281c112210c863da841b06420ee22adc9a91f4205ae0b593dd0476156a2b9ca1f07720cca0a0c21b028215cc20d843f078a32fc2d3c41b01d6472c1bb8cfc8ae70504ab687b50666052cac395bd0ae60c2c09d81cb0dc6302c3b28bc72d8a432a2b9d587066655b43da856183962a42240ccbb0eb632120a0c21b066612043fd956d086e052c1c881408a8706c4002895683db09c454941418f6a1b8c20d855703da22140a088a1180d120610d833308d3561c21b87fb2ada0e4420d84690396310a234d5870f6a1b8c0a581410617072c60d4141827a1d6c0a095fb1d6a3acc0e5830b277a2f1a199c7bf066620943fd8a8b2ada0f82226cc1b17fa302c2b1907288230fb424043e1ab0e2d945f48b97169a2f841f6841107c22f14ae38973262e2bac5e8894317b2056423480cf02320304a338a0916ed0f865de86ad0b52170c2e24333aada2e5cab695bd158e2ddc003820316c90c8e10d956d2c2603a4227421b88360c8c220940507860f141c4821b2b1e054c06783330f7e1fec412881d17c22fa45a6846917890cce1998323280a0f1410d844107c22094ab943e1864650141e2821b0773072c2b0433386462354a0283e107f2106c1e18389078a086cac783330882054c067844d0396110461e83b90ac2207462a43b9981611043fd86af11a225844b493111126571c1dc8d2517f911363fd8e01089a11a4629444d828a20747164333864650141e2958f019e106c1e1838902a6086c1fc84410ff655b41998825103a36242268c1d1b1e35f4234d3132bcd1136ab68323280a0f1410d8c1b2ada110419988251b1220741919405078a563c067841b07860e240a988d5089a337c672931314951136ab68441066620946c4881d064650141e2958f019e106c1e187fb11a2258443893111f9e3632199d56d0aad0c8e191844085070a0caad4323883655b4a0283c307f20fdc1c38389045a0b2423483230b821f8c0e080070666113410181cb16a10c8e3f18825103a25149a5938726924f0c3ba834f18ca32146688ccb16ca1abc1914469aada106ca0283c3070e0b241fb87e307f20f843fd86e508d215cc412881d0b4e150c9e184728a8750141fc83f70ae62094ac382378a8608dc0e581468a87150c68d86b11bd5169e2d385c98b92172cb948ca48b971abc3568c5a8b9337a463186b31999169eac385a71bd2333c666919f17f5) (ReplayFast.packedGroup 6 0xffc3d681ad159a175c07180e7023a17bc0f280bd133a112c28583cb037a19243ea82970f8e04a41a683ab0df305b432a46498b8a0ffc3d687c5053a19241a185970e9204a43bc8515867e0ccc32a43438b1a12c409883432a69142e0d68015190604ac522444b879a409499a405180a2142c28a844a80a31be4381805102351c0e00a882308810146028844b823a17141ff80c1146d014600a85c5283e1c0c4318703002a1be422585c5283e285cad883ff023a31fc3b080511e1a03e46894703802a1be42e2941f07fe5994381894318fe18bc0a881888e0702f438146f98df20472381c95105151be62e286f9074a0ffc51b80bd0a1600540e3811b1a1e34443818f0d1532050c1d5470382361be41ff850b074a02f42e280151a1e34443b087d5052e507c3e881c7002a56c440a80f91a2d142e2e283ff0faa1a8c00187d1074a00542f2811d016e28dc28587c68df317141ff86f90a2a576c51b811c8df317141ff811d018228dc3b883b10de3005441185f08da308ec3ed46bfa4621c7494446b5847e47c234dc9011d1a2e7a348ce09027a2f8233ecd1f199519ee66e8b588c67402c0c691088c433f9430ac18d21bd18167f6818d21cd14362868b648a8b151424d45ed88562d622edcbe103be372a2d9d00503163ea22cec0150a9d15962e285b30a9d158e0ef8bd08ac3506c0f0810d197d157e412830a8a1f14ec59944398dc612d41e390f6879f4dc49f993748667323c686421d87fa207c79541f780fa4dc2075d58701d64cdc0fb855f06660d843cd821d0ad62b9c969421d81d6046c1e783912b0e04342af8333056e07dc075933715924314210931d0b0e1614557815310aa39f44ab905d1ce6117c3fd873113d60b443a9821d08720fcc2d6850e88732dec5d0870717a90f3eac3855f0666108421c83c5079d157eac383568a9f506c0f0453389ce14ca2a1c6cf0e8113b62ea881d14810ef62be85ec86bb2b740ea8ae8861f05640ab8c8684d308b4a5a851881af035c1ae8b50826f0ddc03d81370d2105561de8ada826f055409b85352b6d055609b837700f629dc9d081551d9216242c585d30bb64caca9d937f26fa29e41d683af002a0084303841507ea03bc1ef9567057e3afca62845f12ad05561bb807b025a05bc09b84ef2742181c53b89090a6a3bbc53c82d7076e29cc2364137a9d614d424f853506ee01ec7be8f6914ee05ccb30952f110209a4ac38497021a0054564873b14c202d2091c155061e04dc2768122834f1ce40d38ac8870b0c4420983848a3f047408d80b72a3d14762d689de8a1f181406c855f180d13761fa859c89032c8454382031771119e40f878088cb02cc23281dd17a111963ad841183ba2f9a059cd8108ca35ec6c08b97027a06946c584110f721fec24085a50f4a26e42f881cb152227447fc8d7719c6129405981b510ce435c2b3883688232e5c2b084670902362c6c085a5137227447fc8d7719c610442b28b9712d604f405996068903119c26e84811521119e2338b9689bb36244dc8093172e077458b448183962e5a233c1df1585119656184650eb60fe2232c1df172d0fe60ef8be6862b3624713875b1c11028e46b87af084603bc786826b0c420c541fd89b70146143c1f8c7d319890f3e20a90ec83af077c0eb435786ae075a161d4a300ea4cda139c27318950ade0a282b705864e92050c0a107bd05a62ed80e702d10b0e56482c3028a0f3c00a81e107f207749f88b48879f293c26e42c390420512141c41d1cb607140b08a9684370cd420a96210616086c04888250dbe047440e87fb2b0e050408c8ac7075a033c14183f1090255d2141c3ad0ff6159c24a81732aea033c37186df1e1e471c240842b05060f1c2e481832305086e08e8091066a0c2c40e88250ff61054b10814104360b0c2ac86df2b0e159c24a8f0f161a31046228c2319b23142161c1192b0e471c9a4956727860f3c5bb81cb1f6a2fb210dc3f52b96024420a96210616209436f811d066a20743fd9587028204642a18d0f019e03940748113011a0c4c23285890ba6282c0b982bf058604c419e821b090e123428f421b8dbe086a232c313019e343c36f85eb0b02282c15f82c308ca1854098854f067a086e10d851d0926119c35a87cb18c5086e3cd821b0b96120435a81850396158c623852b22cd18569be81730a9a3cd4a8495671d7d119624684648a3f3c3c28ecde908a2119e5868c410aba3112232c6df07873c3caba409191aa09ac185881d104a1054b10814110fe0eb41e18f630f66024451f43c3882a0504135830b103a209443f88d5066a58841d680ef11ae3d8c0a48f0d018224747b9953903de38fc73443358786235413583f7082a58840a085af0ad21ddc68785890b160f7c232851f066a0f5a232c46508ce24543a58520878715a41e1450d83962ff21e1c3c304e2143408d811d01d2250cb1a846708be032a286c9430282561c20a83c3078a10e41388173075a4c1408943e19c5256746d343c38786150c185881d104a050420a887f07c23f3410a43e182820f0c20a96210616209440e87fb07c20464067850d079f001c36f83ce87c3250c0a0958702e60f0c20a83e1003254c4088856918f10f0e0a089432b0e0f0c0b9930516f1143e9ef811a87872de44a181412b0e05cc1f084152b9a0f0c79c43e18b5e)))) (q (q (ReplayFast.packedGroup 6 0x1dec507874304d6108c07e85611e663ae4b3085d51efa4ed23bdc0fd0efa3e0c99b877b0f030ebc199908e83b71e6c0ed928c85f34264851852d20e1076e0c982f903b51df619983af021e3fda2fac4212a7207221cdc9c305f20e6a171c5f505f20b8c699468da12a14b483340d381a60bfc17c877c81a71e04069868d18591e0664982fd1b611df665680d317f51dee06882f9181d1bb612985c883c75a3c1fb83cd1e11076637681d903c51d76083810f1f1107f60fe874a8c1f183c37d892a89e7201c2798df28e8703f41798a0f05b90bde138826b01890b9e07e82e701590bce5328c6505ee0bcc64c419383263232385c04d0935078e0f18b4a8d1b0bf45f8435f86be11e2158c0f701ea01d4b9e42af85621a3415782ab22811a3683082ad20d90ac689c914d0562418a32cc8a70cb249ec29b92968cb314b44c845f78bee45f40c090168bef066c0c28fb28ac3549c7b9451f9d6244b426a451582e61834a248a1a899328349968e3b26d5129e132859e88cf04ec5a2445996762c9c56d8b310b462c12222cc4703962f621acc56708cd0ade73a851e8553005422282b6844b3cf4abf8e75093506fe359859e83534b2c1128eef092e4ad496586531eaa127c38a81a9241619bc03892490e464b3432189890e8606fc15489af000d0aa6321862d0d0224a49c49411006e41342668e8103de13f43da87c50eba4b420dfc25313b2001a0d4d2cb0352091c92441a9892e4ad496581a9037e089696a8727249106fe03592cb0ca60a9c112888911ca11e4294870f124e3d547ab871524921c8c96686430d2a33ec969853722d61a043168629000e4b443e2956503de117c26184c90ef6256c14a81bf083605ca0d4d2b500d64b2c32982a90352001a154ceef092e1c5432582a90ac229c4a1585e88553125c95a92cb1eaa1c549248723259a1c2c1549665141a293428a84350fda005c41442a9a5a601ac9658653250611641ac88870e1e242c49386810bee53bc07c41a98c5a06a4493868084830d7ca0041a9a79a1c3c0f887150cc211e4a0085c70cb24b3c34692cb048218b44a08aef054e03e492487270e460aac15492d50fd24b4c3c1883d094e06a4477968a8d1b196496793cd0cc211e43be86630a52198438781f10e2a25045778351054e5224386827b0d1a4b34318883d0f061e7496946598cb21df611d92488cb301ac32c870f279a2bbc37794008ee3174c2ea884d259e3b7c96944eb8e8e13aa3b6c75326360f1a360ca3d0fed112e2d7964085d73c344a340ad8d820bac57480ad16110bae22582eb18d51b0664c844b166d1afe4fb8c9e8d2f1b0434b45a98d7e4a121edc3fb15810e161d3838487b30f6c1ec44bf8b5212fa056c2e301591d9661c810c8eab1cbc40747518aca40aa2ced5c90029087610e859c8127024c086474b94aa16723a4cc1f00291ce677980148e571594b814713849228aa30ec2490c391c1e53e849a82032064080439f9bda20046f5439b873e0e6c63e41898516142c0a4405180a20622382c2fb05ea0ba462b46ed9762073461645798af214b429591508d8333c48bc853725e91a7e8a385790a5e491234dc26b07ee10541ef4697a2ca4b0c29792c488af115c59b40d58d3e165a068c0d101aa2fba068c0d101a631b2324c73b1e1e2cda2e2d42b1d8501fe33a807f0ba64dd22e1c76118fd16ce591839f162d112e17c844a8a8b001c7fb82512461115e22b8b0b0dde2c4a28acc7715ee0bac665444b85fa0b8c69843ff85c20bec6a8417180de3df44b88170850701d44da41e58dda2f220cfc19f033606147d7419fa2f6060480a418783ca26f408c4017802e171400a83ff030e2b3441181c7234a1c0cb1095f9088616141e583cd08260a6c0b9808b03ca3a9c0984187833e00542e2941f030d067e0cf80152c56005cad883ff0f5a0a0a223c1e51e1a04621a4cb6503be326a141c08d092a0d1407c83491166175c22382830d7d0d261a485d7088e4a14141c333050618ba223c3b105060eba1a4c0f919564b621a2c0eb1165067e1a2819f002a56c42e2834912f2109c41187032c42031c20983ac8693005456685da868b005c00a8d230922227a0cfc0150ad2067a1a1c09f0231067e2e280152b62067c411941f12f1067e2e18014830f00542f88823116503966b28447179d01462d9819f030d005e00b85c500a2128459280152b620394333868a81cb014424c8017802e046a011c6750cd2126a00bd02f002e112c07480e5002a024407580291532008c1d586f90ace05ca011c44b01d203940148a99002e008c3e9801507fe024413580eb00a2227c2e287ad1416284c1658343153a05cc1d783450a2a0d221a1c44b15321924072826b01d6014444f80152b620ffc30486110d8226fc14e8e51068605cc3458544802f008c324844b01d21f4c072826b01d6014444f80150b8a0ffc3d6814b10c6284c01480172dfe165c2588697137e0d0c14e40238c92112c07487d3002a0ffc048826b01d617142f287d1023a02f40f2802319060b1434d8b5880470ffc1e58313004519262b48014889700542b4844a8a1b27240ac893e8897112c05b811c8897112c145830501f6547c03c86490d361432324c5c500a2126c00a95b107fe071c3ea87d1050220546558cda8a17008400d80fa8897014444f80150b8a) (q (ReplayFast.packedGroup 6 0x39f43a1857b0b1208ec1298a0b244a09dca5a8493260d0516a0d81e106ae11c420b864f021a2b2400a8123028a1cd47da41a79316260455b4145834e506c0f0811901c611c422d8357082e0fd400a8123173a06b427081451d2e483a0a2c1bf028913865288a0b0b023ba20a2d41b03c206dc154814509c106fea0d81e1036e06fc15441a7a83607840868ac90232038c1ab8651002a06dc15480eb1cde543430c86110d321cec249879909a6125404681130c460d8497284e1028a11440c88ae7028644320a2c357082e506c0f0864f0ff60434564865101d606dc0d38b07028a28ba238d41b03c20d5c987841701d606b44d684710232047473786092acd11c6a0d81e101d638ec74f944d0fb5116e1ab941b03c20054091845b03a21e8c0b18471120114768f3823f1fc513865dc86b318e511c6a0d81e1137a1efc088804321be06cc81b445b86ae506c0f0810d1592194400a879b06c2494a22cd57f08b10e56023839488b3116c73a849e881f005420b83ad26810e6e40d905c86ff060c7fb41ed83da3132179c39d18490ace0cd8c70850f50bcb24878a8483027c04b936a83eb190c54641d989ee1eea0ebc0ff0c9106d60ec8b3682770bcc5828ab1166d03760eb80dd166e0fcc0e581e1104a2c9c2d58ae31632105c7fc864f0bc22c5c09d8459036a560c43388031665075e0eb81cb15c5075e0f080dd166e20943f585d71ff22c5c772845881bb2c9c59680a987e61ff471b896111e24c443d285ab034a129452586eb0b9a14749a1865d1e4e56ec45f84e1015214c403280dd292611e20e0cc5f061a1ffa02cc6b900b1069e5fc801518910516793897711361bdc5db8a211669048e0758a2681b303ac1b240d780d60902058c81906fd005600a8357034e153a00ac54f06ae03ac00a956d06ca58e43df80d70382293c2ab82b30276051406c83f3034a37c42078cc712e625dc98b81f5109221d4a4e87570eb231845428c07094a02c405486a70dee048c85641c181d6043456487fb2d22174423840d7821a2b24ab680eb06ca17044cc80d70f7e27d40e080e303ae26f42198167062e161cae68133073604740528a4f0b5a0fcc45d886b0b3e0a1c2ab41458b5a22ec0a28866873704449d941d780261fd20a2d311198e036206bc0d7159204342a740d783ae05143da963901ad075e3df956d03ad05160a280fd15b210741cd414583c21ce40a2459d903e1fb42ce4801883a26640e08a4501c605843fac11314b11fb6365857f265a123c3a040d7937215ac57380d68fc7046c740872c8e17124cb6b8a8c8d3f1c2c08e40d58832193a050c0a101a917763d785dd0b2d15e62bc869e8473057411c82308f571eac94d420394022d3c1018bc0815b02b417d8b368a2f126c28b849e80bb091402e954f14d91f6e39d8f0f15911f56019825101111f4e0e58b7689af16c4158809f012e135a3e8c627266e513c4df88288f8f3e8c0bd8f908f8318cc38c86208f731ab443947b3a2de060480447a783be2f12051c0a307f65c7c08e8119236e01b413687a722b203ea3d3c3fb2e3e46dc136811d0622107c7898f7b014657042ea829f0f4e528c4ce880d1f922a540ae8fb506911e9e1fd971f236e09b408e811900da028c07d479d9856055c6c8472d8e7e139424d46b192fe1ac45bb81df03961cb23c9cd0b07611e0e64c81d517f51e060c0917e8efb45a48bd852b230d1dee2e994b31d921eea396cc030e5a30b2050c0a10b2d1db6003971d007e40023aec2bd02962b0c87b41938326330a3a1ce7d1d0e032a380cf1f20811b060ef8be88573175c20e896505720712346d01d030206348c391232c364e422e7c12502e1051e0a38b770d62173a15acdd1056a1a34679436f86de06340bd8fac8d1b1abc49a8de88beb1b043fa439f873e36b22e1cc43039607545d5456d916a077c48345618222170a297c57b0afa508c2a644f5895a204a225caf90769035e37180d7029644520e1c8df140e070a21cc6e902350c86190895f1295108e0b98e7d082e024c2eb8e8287530f0476e439b930a0512082d00f020a494a17cc619225a3a3a171ca9103a62aca165c41b04d64f7a142cb6d19360bbc67a422f829610e2055d3a5075e02aa0edc68d2135040e2b687010a5e14ac8b140d385f2034c2978537212d034e4549064815703f405583b5050a076a055c2e301a60ebc2e9856707360a1407e8333045e023ca4094270a4e040c023826b2b5e3da49398007250647ec877904104761404055827d158a3172117c06d00de08bc03984f48207034c2b3839b01fa023c02395af1ed2040c16882cf08425ada081c39b01fa52041d7833307520b2c08143a98736034c2b380fd011e011cad78f69075e509c14283a9091a10aca4083331ee6108c39889da8847294414f80ab20810ea62b380472b5e3da42e98eef09ea41dc21082cf0e66276a069c5d30ace0e6c14280fd05e60b9c13583a901a6023ca4094271dde0a6c4cd93c307820b3a069c2f305ce09ac03685f501a61e021d4c26b296611f423d9481284e0a6c14f83c1270e4d3a1cdc39b0ace0ebc3ae805118fe1d849e3439b875e0a1407e83b503b70ccc0ed42858efa1d0c3bd8423050a09ac50780fd1ee615849ef949706123ccc49894270a4e011c7bb829f07524ee421587830eda112c1cd8b2e8f07) (ReplayFast.packedGroup 6 0x171400a483193b600522bfc57f002920b65798014818f031c00a48279a1e0052284c509002916ee2dd8014904b33dc00a43e587ca0052411ca7f0029208652280148a7b14f400a481f91da0052406c80d0029207650a8014881b103400a481ba34a005240ccff9002920564e88014901f240c00a480b94460052224c449002920264ce8014900f275c00a4803abd2005232fc65f00291ffe76180148feb3b9400a47f3aaba00523f6cb7300291f8650780148fb72aec00a47bf93c200521ebc3d700291ed656280148f4b2a2c00a47878f0e00523d1ca7100291a1634280148dfb1bf400a4777957e00523acca4100291d5e55c8014804b009400a47099276005237bd5c100291b46b9e8014838f071c00a46b9ac420052313c62700291ace3f080148d4f253400a46a5940a005234cd1c900291976a6380148ca356c400a462392ca00522f8d60b002917beac180148bd7576400a45e9942e00522f3d45d0029179652d80148baf565c00a45d5a34600522e9c97d002917464a180148b9f525400a45cda85600522e0d44f002916d6a0f80148b63518400a45af8eee00522d6d3ad002916ae9b580148b3f174c00a457b8bca00522b4c5690029159e2b380148ad716bc00a4557903e00522a7c819002914ee2ea80148a63205400a45118bae0052270c825002913664118014899f207400a44cb8be20052253c5ef002912062f5801488e317a400a44678bce005222dc5b10029113626580171e21103e00a83910332060c2028fe52292010c0a885ce8813122c272811a87df18bc1d885a887d349547c992de83b3005433785b1131231d40154165802a05940ec439d95e24fac3ea439ba89244021cbc0291fce0b5cb694369802a16c43318281260e1c320d1c1a305a10d9e00a85b10cc61c221b2c015023a125424991bc86c71fcc00a43619c5a1e146d44357ac560052193c01500921d84092817112864eda191c191031a404a18dc14703ba2bfa186c44d01650bfe87090eb0a564372139c27307690aa63718173156628c48ae427384e61e6c0b982a922be48e45c082ff02110aa60b9840307c217fc17f914484e714ec568915e84db00fca824265963e27fc72c421f94d60052101d16f02f6441a0f5d66d023507861fa834c83a31a6416741c19e224ee20dfd69f0235069e215967f19ad0696121920682bf490493c824f04b6097400390031c6a4ada0a2ce3b1d3e1d02091cfc1048a465a086c8310e79005600a8cbe81b312845068fb6803f427c0af4015a83607840868ac9002a0d5c20b839b2836078400f81bf158e03ac06c87ff1752282464040d9802a325c0a281a7043e007c0df839d01b20c345ee82d9283607841ab8015024647a206cd41b03c20d5c06c81d102a606fc0db82a90f7e0fcc0d287a506c622bc2538832828b005464b835701b21e8c06781bf003e506c0f081b705521efc2d683f3034a1e945ca8b21175a0fbc5cc8b4f08ce099437b83972b12216c193886704fa22ea06cd41b03c20d5c0868ac9002a03643bf8361103624b206cc1c101b2069c0a2941b03c203ac20483648383007c19140d9837e007ca0d81e10f7e069400a80eb02a6528c06c8b9517522c845d68baf17320fa45a740d986ae054c8e580cf2946506c0f0801f037e2b1c00a8123034e03640e08bdd177230640f58a0083830b642da82650406272c24041a7a836078400f81bf158e00540d34145a836078400f81bf158e00540a281a784e6001a0a2c1c1034e05120e0c1bf003e1efc0d2941b03c200540db82a90f4a03ac5ca8ba9175a13645cc41bf803e103c1ab41a7834e03644588975003e0054a0d81e106ae048c20b810d1592103c563905d075a1fec40d918f198e080a06cd41b01b207820d3d41b03c203ac6744145803e0054a0d81e101d60da41b381c1043e0fba00fc5c1283607841ab930f021a2b2432880150246105c5ce81ad028a069c1e9826d037e1a940c386230f360d8400f831b139a116c4c984711f8e08ec7ee4471835a0514a0d81e106ae4c3c20b810d15922e740d383d3037e1a940c380150ca209b4311879b003e0c6c4e6845b06c2048c24a86890d0e001c389823b0a222b9c90e431b9d0a0a7c19f868706361c4a00fd41b03c2043456483570ca200540a281a704da06fc352862306c21e6c9878123082e1efc0d6801f139a0cf4267401f803e506c0f0810d15920d5c3288015028a069c13681bf0d4a188c1b0879b173a061c091845b08e21f2a00fc145034e09b41ab941b03c206fc3528623173a061c2b58143283607841ab81bf021a2b240a281a704da1a943118651002a0d843cd930f0246105c0d684e1139a116c00f800689c30054a0d81e106ae048c3df84cfa4a6133c0d99033048e4162267d11b048e43620dfc1a7028a506c0f08291023a0234a0d81e1021a2b240d3814505220474147845b06ae105c32787310e6a09b4328801502462e740c386230f360d8423887cb091612440df447183222b9c0a186d1219906fe24b86770ad6144426741a7828a0d5c20b941b03c2193c98783f5002a048c0868ac9173a06b44d68e690536116c39a80bd016e069c5054145802a506c0f08357024605142388900828b11c422d8357082e506c0f0810d159219441fa801502462e7407581ad028a044402087a323965214003879b06c2))) (q (ReplayFast.packedGroup 6 0x7b40e58c168d7b138439e426f81821a1c226412381820fdcb3a826f02463c2443a844c824709bc33283f70dee204c07e83d3079a52d41c7880f0342216409186bd0b961bcc49f8ba70a2615e47de823b10cd1bce8f1926d203a48ac11d80328d7b24040c94123a5ca064c09180e524cd09be060826f079a52d4407868b03421bca137c26f002e0fdc78486a30c72000c36c802b0ba60c641d6426f87ee09bc78486bd2771204e3318ace813f02741fb8091082a001413595ff013e4eecb3d409f84d61054ae593bb1cd1027604e80912d6e3d8c78b409d87ee03dc4098f5b023a027c04e82a111e223f424a88b691fb113434548f189261032079caf126c6082a03bc07701e51eae47687aa91df4f1c32448dfa2a64cda44fc4e1199521d62e984e114f51f5628886d1038a10741d7833319cd037656d80dd16751e260ee8b648f0b1444b2743e987d2332a3c0c511094d1d6e5fb81cb16bd1c9628692d88d5f32540ac8bf083ab109c0ef81d50b862a44b428b428ac7158c3c28d6901d631522b1cd2901d630921fcc7210e4a492a101d24d0e4e4b5a0d0c5590ad2159c101814f011a125424883f903421a941d8862f24621c8c94241a18dc6068496d872324a1068678786e501060f1c05983a10ac6024c3c08a910f121fec0d086ad0d5e1d6c6ee95151a1106867168e151c1658740ac813f034225d23c4cf0f0e2a0c2c490944704323ed23c0c0930e2a13b437b82368ac70f1c1d88ac305f648c21fcc14f092a159c2b487810e821fec2ab84e10dc60ec431783f901664a2a1fcc78907f2158c6dd478997b2077c6df43f9910a0fe46e847818ad2176c35286e3029621d2239c7252021096e0198006829f15a40a58473029e15a43c083e71996437c1f3825b04a21e24352801707622b1c860478188e6046c08e856711de1a94239811b023a053c10187c10f021f5439186208fab06348824781a38a59dc9e1890109da1bdc2e44473829e080c2b484730f02046c08e8fe50f823e543ea91c5096a59dc4804879899e4f0a3c0c3e70f021b8c18a8f9c8fab1c8c80347ab913e3fda3c4c6e310e91e0635285da83c706040c690ae829f15a407e87150f02237c08d814f0906123c3a0873b0aae13840f1403380661e2443c87d483c71b8cb3291c5076218bc80c83c724fe1eac8dd414f91be159c2b4811b023a23bc35284e10dc61cf43a0857f238a078cb3b883f12020f1c25a814f221523be1d8862f11da01240a8818122ad23b60c6819921dd237e2b4811d02361ecc2af86a509c21b8c3a096772d3e403448083c68f670ec43178ff68f031884239c56902950bd61d8862f2461080e17a8203023a046c2b3804902a21eca17ac47305e91d4e3f985df2036063488f447384061e021dcc30b08710bd610183b110d10af615e83e705ea0ee2101c2030d4a0ec43179286840715a424a8473249a02342b392d70dc64b8c1e3825d0296080c18a874109c20ec494342038e2a1c9c10183e888e7493437192e325ae0f1c12e824708e60c5478791c5241d11ce39d8741238a13841d891fe84071d4c3e8820309b2005c1d88b59298211ca101c7530fa2493446f81730405237e18a8f0f078e0bec56184cf02822484a238219000e094c11d921e8f031a942b486e3023a046c80488ed11de21a467688df0f02097c1e348ef823a0124a1c87b291db06340c0911d23060124a1c48df8ad2402435286e311be4b8a3c0c7810ec2063488b48df823604742b486a52cee0f1c1d681412d3e048c8f7823f000d235e7088e091c4e38a42738885115a3624ab68da691ab3a7cacf48d183364442467c7272059232e0ee8ba2918f44940bd91889183072c4e448bf8836169a45dc3b1154e0eba45bc4e1099513be27796fe916320a4af683b0915f116c9bb8f31024a00a216fc2df19e922ae0c1818f229653f4870453f8a7e04b40b845f38c8a19040e385f30dbd22a60ea88a783962eca3dcc97f0f7225e2450c5690995227e0c78f94913744140c79284913305c44de852490ab4e7c42a804302c310740b089f8912f10ac11748939f6a326a1eec2ad07b9223e0c6817b1f6122367e881812279221e3b68de1000d04867da89a702410d0e519834326a521fe1f0928c90eb0c541f3910a8ae31634ab78571105121c60c791028947128c5d344d188b6134c26887350b0e11c22d9d4210b6521ae0e689c890cf450c296920890cb0394852454d8b3e120441384970b9a3cd42a64679939e2cda062c02b060619e204dc0c50192026c41f41238246094411d8fd68c0315bc300486388b606c499c44e99d5613a42b2847090b719049b640d985ba036242ccf592b6d092e125924a8e0b005c1fe955284831c1462c82df18d502a65c38d451ab635740548d38802b090400a44d789ae005215cc2b900291dee3bd80148fa31f4400a484fa6d20052051c0a3002902c605880149003200400a484d90ca00522cec59d002913ce27980148ee31dc400a44c989920052307c60f00290d661ac80148f771eec00a484ba68e0052211c42300290ac615880149093223400a407f80fe0052283c5070029157e2af801482e305c400a483fa65a005241ecfbb00290406080801489db13b400a43bd877a0052048c0910029086e10d8014866b0cd400a4839959a005241bcb71002920ce8de80148b8b) (q (ReplayFast.packedGroup 6 0x69c1018978834f1d0450e83e882030f24080407d8ad20474306807d034e207a03ec00102e60c44306807d0d56512401081a70196005c14683f106ea5b54a629374834f030410b41778a220ae41ea811b037a2aa41e480010203260c1a640d189c220c43a087e3023902c62b381a10c1a0a5481140a791660ec428885af0b6202c42d986e30eba07a405340b18a2216c42d786e301620ec4021811d011a03ac08c862f045e052c071875d0866077c3cd8227247243e41708b851baa2df2058c3b10ace0d642e888270bb21b8c0a580b12c7205b42b981e9014e0234045811901c60e5a058c5d102960d6437183b10c5e07543ae4059816a39fc3cb40438caa010c1d8804303fe1f842a7853b00b21bfc39780b1034e3f14a7589210466126c321860e816305dc05887e101ee010c32a862f0a9e14ec3fa81010ca20b7484080d106b9040607b862f0dc615bc37940598a9e14ec3fb83c11256040402186550c5e05dc05887f50e7e1a1c3db8059076a1b8c15480ab05c648da0bbc54f0a761fd4021865502ee1a2430783b1029602c414584ca877b137c847428b8ace12540b986f880b3153c2b2805882ef153c29d87f50086052c058865503fe1f840bb8567077a1acc0b983ab02da1fc40d384b5051642c21dec54f0e7e1bfc76281ff0d46000c29d80430caa1f843f783bd08b61b1c36786cb03f61874200874f0b710ef60bb854f016207fc29d87f50fc20ef424886431d0210f423643bd82ee1f842a781ff0caa010c058873f0dfe159c204849b2cfe5cb41d885ec82ef153c39f86ff0a7602c4021865503fe1fd43f087bf0bd211c41de86a909721284426889d2cfe0eac0b688968163010c32a81ff0a9e14ec3fa87e1019a1f6c212872f01621ce441093312dba1f9c31781a7045d02c60ff80430caa05dc36286c9080202c20bbc54f0a761f6ca5180cd0df6183c3a6865e808707fc2a7853b0fea17ac2b386ef019a1f6c212817703861cbc42d83db0c1e190c322849b00860d2c1bd88208087109402193b710410f6e1ed854f03fe1bbc3ed80cd0df617ac2b38e890be10f6e2a7853b0fea07fc37781770fb6216c2f58567084a06b432a87e107f617e42fa94b5051e0ebc1ed47118d661fcc1d797008ddf195445946bf886222d22f8c5f106ae1b82357c5ff123d1aa60fa88bd1d0210f232ac54f0a761fd40ff87a51452216c20c864f02960abc2a787a50996159c2d686f7145207fc29d8759286e3a244f485d306f60de432287f50832193c0a5885b0e5e015c35f8d4302f6453a157c3c7096a442a0ffc54f0a761c44344860f20be07fc38886a913c617aa145c30f0d5e077c59f41ff8a9e14ec38886890c1e0ccc1d787f50fc207fc49681890a16529c2f584950ca907fe2a7873d0e221a1c157853b0d12183c3f0878d0fde07fc7438821051507fe38886870d520abc2a7873d0fde1a2430c81ff09d614ec3fa87e10bd60684b6a93b710420622354c7110a9e14ec344860f0d5203343ed86fb0e9a1bba354c54f0a761c44344860f0fea1f843db83b502e61df41c8833314521e943548aad01ee17fc2b782e320dd1df62a7853b0e221a2430787b702e61df43e083af22ad1f062a7853b0e221a24307905e8f6f153c418477d8a9e20c41da87110a9e14ec344860f0bfd1c462a787408de70b8c84846efa946197e73e865e8ae705b43ae44b99d7622f42fd43f9865e052a062c1fb01890f5e31b950304150d861ca9634860b138439f42af8a9e1d0439e86891f490a76a878208852f047408d8e8100f20f3a12cc1fd109d055e48c8fe504b2492a084c1091b3e055c622404f824a013c014420387f2080a137c41d02c207120f0c4fb06b5067e20b817282fb074c0ee93a9182a2d1a091d537023902ce2b58143131902a637586ef1721027e06e8b3c813b007c1fb86f70122046c08c8041016e0274000863f2cee0a3404f956d091a1384a1a93c30d1612540458207104e0d8c5058173086a048c093409d803e046c08c80c10926024400b86f707ee204c04f84e1013a1254045829d2ca60f4c0598327015259c41eb814a8153046c24688270f7603f4ab68f8b024605f40cf82af0152355a0cfc185259d05f62ff877c8247209c3dd8103127d02ce24a88270926212c05995d703c102ce24a8493104e212c2469671000e015c07290a9258e4acc91492ff0e2249aa04fc4950995027631c84e111f9015e25c80b2803f027404b809f01f601e402b80f702221bdc07e951f060a0a2c091956d033e007c1408297277222dc27085670ad2123c0c4817d0f363e5c1378ce10eda223402e900e84df089c3ec857282fb1e6c2b4868d032605f47d7817b1f35007e0cf809f01ee02741458097060a547c08880fb00ae01e4091956d0182005c37b850b07ee28fc13788b70ba6138421f86bd0ad227743728f6703120cfc1b78567003e310c7cb8361118e1edc6294361844e311c09e85ff1f0a0d8200fcf970396089c46387b717b62fac00f8ba484df4f0c34586f30c16182431e84b10f8212620cfc09f01ee02741458097060a547c08880fb00ae01e4091956d0182005c37b850b0c26181c30886650cc612c41378a3f0d7a1bcc3e08f790bee067c46082268f8315a42bd84670ace586c71f90748de71af4450961b0de507b658681ec8de70dbc7cb86330f82) (ReplayFast.packedGroup 6 0x16c2458803000e01fc776405b80b601cc07a80bb008a018c2b394eb1f6e0a14173406380b6018c03980f50176128423084cd0e760c0c79e80d880b7018c07a845b017202fc10384a108be1184262805b052d081e031807301ea011423983af07620c442b484830ace153ca75893d017e02e422d811b0812202403c94e50b421cb407d873b14de15ec2638ece80c701cc07a80bb008a099403180f5008a02ec039820704cb122c243845b103a132c40185070b76209c03f8f4d0bf61f2c5b781cf0e6e098e2ae85c280e703d405d820f04c601cc243848b29021bc4401850717763d32131c0f5008a018c106420f80860c14270866d10563c2a106c0f5008a081e401807f184d080617e8b5683ef116c0fb40f5890a199c22d80f503ef00ac98386bb0d1503d62448485018718e407a40bb8176030c33386c3091203d2061c0c1018601cca4040f59e9a200a061c0bb008a1284031c56700c501861328061156e08fc78240bb890e0114242845b018602ec2418461098a016c031d4eb184d016e2cf95b708fa092458a404588b600040228463141a016c26280bb00c6167c23e8b1480c70114506805b099a16cc2b98ea508c61184241848700c603d42a181f718f103d6060866d08fe192422d85b5281e0b4471586e680b70114506846101ea11ec23f805a81eb116c01586c32e75016e02285b30ae6118c241848700c64dd49b882070fda283400e8ea52cca0cb4231845f0002130c52686cf00b6008451d84fb10c6144408e80f70f86232202dc3a508b600a402d84130bcd016e22d805b025a05cc288859680b7209c09840458b6615cc107860708f611fc2a5805b0d4638ec42e85ab0b1a12b407a84a1008a023cab381132cfe20741898131149a0dd40b940f58c0e11ec23f805b1c76152c33a866d0b460004100846f091603d457696c5066e08340e383052a9108362d585870f6a1a8c30383af19fe08341cb821d0443156408e93c7080e0ed44648b0509ce171c20e81c51cb6054c1318539120a2244110965105122b4c1f98dd0841b047409d93c71fca0efc126855523e103d671d85ab095a1634351885d01ea0ec41d7820d149a0dd48e0802881eb576c3e180f50dce189c2b7405b8a96134c41f8e390096016c2568219042e00a419689cd0262067e1ba819f075d083e2d185b30ae6000422d802b0c8a134c7a6883f05261654240848b0ace4dd4a72820f29d617643ee878b15bd176632285d909a5083e22d85b30ae6168c015864509a63d34240856729ca4dd42458f3d041e176608d970a841f191426985a30182083c1d882ed0c4e1b9c3868f0f0cf1168e22d85a28b67116c33384850c7e00ac2d1c4ab260e38ec2d545738ae6122c2b394eb19ad026e04d84d28ae7200c2dd807f19ae13240398487081a509a04dc04b0135150e0158e33042d0bb6270854285cf2c14110c2ed164502b617380ac801306bc00486cd0441153e4d9800688e711ccb89800704aa095c7f44473800e11cc7fd82531fc111ce128967287d7071c4d18315073f0c3402b81dd01262aca0ffc057111e0faa0f4c1ff03d10e4e084854e809b0324065830b009a008c11a4085872637a41cf87fb010a132c24a85a304061bdc36f4085872637a41cf87fb010a2c9c26585a30dee175c36f810f87ea0682042c3931bd202140878fe50ff611cc38f90090eaa402a087c087194502161c98de90ae616cc042810f072637a43fd847124961c8492686df2be207bc13c92510c4a190c3228887247a289443e410f821e16ce7f28727200d15ce17e80871fc90e4e1cf87fb02c20e4c65185bf164e16cc2b945bf914203422d9c305238a1d045318e3b278d15ce0b0839f0c4e046c61b81d3164d0e4e651839f0ae620643fd84170c9e3e8422086d10a6a24040b0c043073e1fec1c988b7114202342b38495060a1b946ee8ded1bbe15cc1cc85110da205846cd40598f362a0c02c4573977a072c61b439f873e010c2b945a39bda1ff46f545739bd234846d6454f8f360f847d944ef88b609249ba802b003612ac83a44eb8c8213aa25cc5cd0b6911c6925924f0e36495221ecc9b100a334a21dc5e120b510a6371879b07c20c5497743b3971a2ef45f383b317d110962f18be881a715bc0694401a9822bdc5048b1687d30c549f043dba1564c0c97e926d119e48aa1eac60b2b9d0f26054886b08ad07962b7908a8153305c05481e517050736113850f039a311c2df8c54872f1e9c6d98397178a07740e58b2d187a1ce49f888a10eee5a4470083f51bde376468385a31af50e5e27087a71b650d760c29156824f528c28893b5127e049a1accf0f19950b8e1e6843a85c3125440142dda38a046a15ccfb325ca44dc670899300650ad68fc922f048a3fd2154c6a5273a1cac1d84295803251c4214816e828f0ad40ef8146851713bc1b14233849e0e841d188ab1ae215746b741ff830205ec7cf41e99f66063485d41018ace069c2478100834f15a47404101820201340d3864708c207a43b0811a83d305cc61080cb00324e52080c04d035a144408d809700ea1d844de8a13020204b41ad80cb19de566a0eac49b03aa06b4288811d02361a7c04b80750ec226f45098101025a0d6c2b4846c83ab126c08e81a782e60c44ab6860d0ad211b49db8101034e15ec21c8b79035e04b41ad41a78e82))))) (q (q (q (ReplayFast.packedGroup 6 0x11e24984951066011c24a80050926141c022845b0612120441384cb0b12162c7a694351c7652d4003806d0116030405c86cd2ca601c40b9939f115e04ac06f80c3070e02a420981ce81873d4c1ba947b16dd02a61a58387082608cc2e1855d14cd026e4e48077839602a2038c045000a141c24984950612132c22d8481008e50d403680c11e9a3d4c5b784d9017d01b6b3083b50a4a034a023c4950926030a014c6870d1207da008cf0f12f1001600284910052001403680770da6283453980eb0022011c02280bb146a11840898303075e1cec0b281fb045a041a014c00500da01dc3698a0d14e603ac0088047008a02ec21580710052124423083030e7607ec339822d0666026c0b98659039d026e27b877a811f0b4420d88f880ef01b40758011000a117c28380f500de01b40758011017603640368005092201bc539811308c2004405d845b075e179c20d8ab5013600ac11687ca80df01b4045800914e6044c00284610922011c02280bb08b6185c047806f01de106c18b809b00ee19ac0159387098212ac26a83090752001c430950104a6093c1ae929080ef00140368a730226106c04d8045008e1244230808b0012185c047845f01d6004405d81070cde09240038253049e01dc9cf83772522064487941078f9603d613181ce81df0114002804700da29cc24884610226185c04780eb275600440b98045017f040c0e7408f89ee05944b7836280df01b4075808f02e64e7c0378377080901be002806d14e6044c075808f02e6106c04d939f00de1244008804501761f2c0e7819105fd026e000966501de2832047c06f00da001424880eb002201142bc81ce80ef54bc16083170712209c1fc8e7080df0014230861700da022c0048a73022602ec22d866b0f4200ac9c3841b062e12ac26a94bb061203041d48a0d017d01b60028047008a0edc047949709221184168806f0606185c28382d1076a040c45f87a080230014023804501761054008806d076e023ca4b849108c202ac3c582d100de085c30b85a70aa6001c129869714ba2cca036c011000a011405d80eb0282024450684910a0e05cc2e7800704a61a5c2224011800a00440a080eb008a124428381730b9e15e4222405ba87e1b6c5b78ed6802310540028047008a0edc04794970922118405582d100de185c2d385530af20ed2002c0450176125c2b4856701ea0044055807706120014036805b09a616ac4b685270da220e4b5a857f0c0655b44aa809b020e0e7c928410787ce0c54874409b84020fa459b4077802202ac07a80450176125c2b38077022a041c12980070ed6026a08ac41504d650bc1fb93df2902187a083d6610c4e14941008b3705de041c52e8c0902b241aa03bc0bb002202ac03b924a8157138441540778022105402280bb092e159c07a80770a0659843138525015615d416882d3285e509c2939481022a559475f941908022c1208ac5ad09b2071c08a847105c653c411680e187c204248a840ab8022105435c8011017603d403b80ab0f4a185c322800704ae3ed4a80923081570a1c9ab4077882a134c020948105ee4f7a008c0f5008a02ec24b856708b600447a684d300820c24a408757076e0b444dd8077089e4f9c2534077875e0ccc91883b5015628c48ab401181ea02ec008807700da509c7da40778176004403b83af08360b34135876b1f6901de00882d1075203d402280bb092e159c215876b1c761914a1382cb0d9e187c30b89bb06661e6c2108272802324e407a8071290216ac2c3801100ee0ec4317820d01c20f1457d86c70daa04ec91840e1808a02ec24b80f500e208341d88567290216ac2c985871192072410396b510c2038475b420d8842232203bc0710a4e509c03b834b1266190457d87cf275d01de1d7841b06ee0724464401181ea01c4a4085ab0b0e0edc0088527284e24e402280bb092e159c2b48077238a0afc1628207041a0ebc1168b28841b164c1a586411076520c3b986731e660ccc10e85a910fd081e1f780a728422cda07ac0450176125c2b380eb01ea05cc045800914e6044c0468569068a13b420a855f0b9e081c1d68a13041a38e441f81310b260cf41fc8fb505823c3c107c10907c245d2106c0bb01ea02442af8749011a58645b78f691f69081e048855f0e92572c0d0846b16de3da20b3c333075e05cc8ab8b810f3903d60a0834481b325e466e85a8817f54041a740bb892602fc05d80d905a2266c334841b105d036618485ab0b0e0b8205fc6391e9a0b8205dc3030c2e0d9a039c53b261101860558b3705f62c8a02dc015262901160228483090e083202accff075d011602d805500c2011403988330916309a039c50729d5018633384852772134a02ac05b00aa121424484d080ab016c02a846100c611ec33a806080c7116c01584ab0a91018602a8487008a24f422f846100b6018478d951909dd01861078055090e01148ca83b100c224f422f846100b6120c342877308c607ec338847f00c6008427d836b0a221aac45d93f92d95018e8ca8061127a00a4031836b0a2204744644063875e04b409488950f250156107839700b6011423785ab09a6161c2c984ad0d9e07ec36596f10ce211ec031811d232a0ec41d784a10d46232420e88bb02ce015419c919507620ebc2b48fb7133e0882031c5ab091616ea02dc04501ea) (ReplayFast.packedGroup 6 0x23c205801b000a046c061d66d120102be2e581090571023e04785692362071c00d800502960fac29a86d103fd023e002856902961eaa00dc63f020a4f4c53e80c3000a006c0478aa301e602bc0048e9f05ca0bf43e195db1621006e31f810527a629f424780c3000a38ec09a811d0b5612b442e8005003603fc00780ac81ff1f0c15880ff166e0b9458841359c7618fc082868b0cca159c53e80c3000a085410b8b6f026a006c09d82010f4a102c41c80611d0e0e4a09ac0050239030e351863f000a0414247868b14fa4f4c07984d30ace199406196771d3e156c06080470f4a102c3e1850f01ca4efa082c48f005103ce31f8005091e1a2c53e93d309a6159c33280472cee3a7c3d2840b0f8603041f084d700c22cdc0828f8c818718fc38a871914fa4f4c80582452421023e31f800110ba159c247802909a629f49e994352cee3a7c972828d0182045400d80c305fa023c28740c38ace0f84047c9d3008d006e0478061011e217438a80f30186006c92640c3800a2e7a00dce3b0c8a001419080450a96006c10a8a0d15da0cb424d93b90b562dbc0e3874b001e0ebc75880c303c5006e71d8005051e1b5c925848f277616ac25681150036576c3e180870562115c31381e480370a3c08a86450a960ebc1d885df1052006c52641158b5a3412079c08f049a47a2047c0051fc9011e0228005093600540078047015a545446a8900808f116c9838f4d09a60114002849b002a003c1b48499064200241d8831f075e12cc02380070a3a03cc13c851f009e023c414872b138a23a4310408f883e1fe4197837b0103078c3e3404f9256213c2ef816a808f597431f8e9f0a960e9467f89cd0bbe20a400dc375138d00562ca8081107d003e002800907620ebc20d832106222334022849b002a003c269401580120ec41d7841b000a0c8418888cd008a126c31c93bb011e50d40398015071e2dac00d811d02764f1c2aa8fed0c0a013c35a8006803700140228009075e0ec4188841b09360c84466800f9d3e2402004c171008e0014022800f022a006c116822b001204d40a44115800a011408a866f045600240a48115026b29f409a8251000d052624d89af08e504d600382552461006e20d8cd71e4a2e6c167863f0cca2682007c005173e0014022821f026a3bc453e96530036003c0a4862f0a8905260a495b4826b04d40b88047000a011424d8e4f08e606d408e806104c216a20daca0d2cca133414680c11e1e217c0da4135800a011410f8f45022a3b9c3d1856712ba0d549e981d90036126c09a81e082e300140b88b9f04c23f9453e845282e300147fb411599ae552c7924061810e2cda023c333000a01140238115246201847fa82b504be094493e8a7d236504560028045043e3d1406993bb27a6068431d863f1dce5c04ada8edb1e4a586c164953081a70014022849b08e6335c2308a0d01820762030c061173e034c2d48dfe81a729f42a24061a5120ef47fb8b9f04be59b4942404786660184918400588b6011c0699661000a3e0c3ff81710ba9034e0238511000a011422d85b501a6159c04684950922041c01084331cea045409581c9075e20d434c8627082e173c07c83090cee134c2d586c30b71072622d85b50ace0234083812b0a22215424884950856056418480c10b8257842354159835a046426981bd004d04563bb86d12946175441483af0612005c52f842a820f226441b40d3808e001403bc81508b619742da8801092a124473a83af179a10ac2d195670ed6181ca284047808e01dc00280d3116503d608c873f028a24847da40d3860a138449082ed0f9a559c7da4077892600a2023c507000a0114023807701a6125c230845f1dde116c24085090f460ed407a83c9259d03d62ae8c4303a6072c56b40d381a6141c022804700ee125c230845f1dde001422d84810a121e8c78784cd02321ba40c480f5030a064485940f5a2d605ec286911281a701140238077092e1184777800501a6116c24085090f46026c92740d38a0e034c0458045008e01dc24b846108be3bbc002845b02b203d437484810f4603640838f7504621a5c12989790a260e14b324107808a1f2cb32854312f219dc1c285ce81eb00142838077008a011c24b845f01a6056408a81730392041c2ae80f514ee347c94141c9808a125c230845f000a1bc4ab6877301b203d46c4831514ee0e8494a415997ae072c62241158116002424b84611dde04547ba82310d2e094c12e80070cb228342a5837306da030454f8131004e294a08ac49708be03d2083c3ff1b7103d606c87cb0422283206cc55d1c11034e28396610a4a001433c804500ee3e0c0698f5f166d034e8439063210614b41da4077ac9e01b62838491008e00140698f7501b24f9c03680c101ea041c4bc80df09da01dc461410781de493a07acf0f1c763ed206cc00509220362069c0050922034c06cc06d0116002400285690922011c22d80c10d9a129c012857f0b0a1e8c7a684c9296a001c06c8eed12f2110453b823106e60db41fc813081df037c16c87d31811037e60981cb1715036623882f105ca2ddc0e58c0081a7141c2488047000a01b406088b309da136407c80b91c762dbcb968fb481730684787956d01530f84084817322e901c62bd85690f5a14c43e4859701f25bfc097834d07de176a036c4f50b55)) (q (ReplayFast.packedGroup 6 0x8ec0c983a70826520c1fc8985055d031601c8111099612540329089086202ac04680ac80cb132c0558495011a00e4925843100ca02b61d7807311690196265849509164adc0328039249610c405580fd061602b4021873f0e823c2c4908e3b0c9a48347da8e9a815b044431384950ace022c056950114ee25743d2872522d902b6925920d0556037a055c4cb092a00e402d9284811f0f5c18f83b0810f220c470822908f2482c29592148073132c07e808d092a159c2b48491010e00e47b78f6d24aa4b7c95786530156428408881510afe226482a910f0b56063c0d9928f011e485c123806b16b62d7c5ae84bb096e14149788443000e09f467c858f10ee14cca1e40ab8072033c08c832709224abc887803d019e125496f862b24aa00e40438567011a022c29f8899031e4a3c055887711a62b2ca7392f1027e110c3eb800681570194329870f279a2844a00921709be39c4a9792ec811f04b473888808073021c248849522ee023c067811100d2495496f92af20aa02ac315817b0072443c06293cf11ba210c67c8007067a02b40d040c58c56194c7b68f6f097612dc25e92e7015a001c129827d19f209b443b9389279a24a4a0084790cfe1c7429940ad8c8a152a047d177092a1754047925525be428490b90210372091c5f7830b16b1023e24a8567010e45dc055808b2a02023a055c183251d023e2ea9177011e14dc979408f811e073c18587a50a1a1e42047c73f12ba157c0e7408789164b02031c04b060d016e3fd88a10ff6018c043808f0722110402d873f0e721944199862f062209641fe866b0cde46ac28a838a811f021c031804307221fec2208e5f06660e8c0478687015630bc0758073133208d4009808d1e4a2a840a2811c81571104453408f88821cfc45a807309961024046869e810f0e4403180870ff611042ef88b30a7624b406680eb101a522430486952b1a09bc2658773034202340914087802e0e443fd8441066618bc33e884f07fa1d2c403876f0ed210f400283a30dba16f467a869505e211c2031c3910ff6110403196391165018e1c887fb08820cca02dc68704b218ba02ac9790d62005c3dc40478d2a13aa022c7470b9d003e38a900b201a3f441ee8f8080132d3445b81df185d00160078047000a116c2da941c800b0024002800f00b6011424f84990c7a3bc4aed8a0d1201002602a8005001e011424c8463093e18f402d8047166e018c04386eb1e8a3bc41c68009075e023c8f88fed24de08fc4148007141a3a341d2408f815a5a8409d4087967a0156002800f008a127c24c863d00b6011c29d8f450d160024308805480c7011c58d81df15a9018680790050a56400a02dc005001e011424f8687093218f403184c5018a00ac0fd8463043e1efc023845b0ffe132c3cb87330aae1a842a18fcb07a60f341e2805b0f26240424f961b2ca5016e7928f0708b1011e007845b0b6a22dc2838005001e011424c8463008e087c265849909b23f2c02d84990c7a3bc463c80512a56240202dc4990c7a3bc40b9840b093a0faa023c005001e011424f400f808a0014007849b00c2011c230800f000a016c40a80ab060a138417680f70e8228344c4860080b70014007808700c2011c23080451f1e15a406980f1011e03cc9fc961b27b654bc118958f082a50bc17b86b900b6075a079d56d0295023e0028569001e159c023806101a6021c07880f301fe023c26e96a9038e07fa047c0050ace011c03085cf0ad2003c069808701e203cc04740ff80c200142b4800f0ace011c069808701e203cc2308a0d2cca21243b989b10b9e023e3d2808e81e705cc03d837d06ee51242398a0d2cca208c1fb8afc81e315a40d685110da2189c48991c506d60d6c47740d3800a003c043856700c2011c2308c2719ae2834b32854b066e0cb41d385cf0f4a034c0d686d10c4e397407840d382e6023e0e681e880c3018402388c8810f00042a740618a22001400780451f1e15a422d84a700c2002445283af083a20240e2891310c5018628881ad08c2001400780451f1e15a403086cf141a11cc2a783af06d6107448981c480c3003c002845b0e760c0c0308cd7075e202ca7d880880c347143378f030ba9011e0078569000a011c068811d00c21334400873b075e034a030c005001e15a402380d11165011e002800f008a3e3c0308009075e011c039c51104dd011e030800f000a011caed8a0c808f047408d84cd008e25e2030c4610ace003c00280452bb6046c2768a0d023a11cc26681a103aa0e9c36885cf041e011e61391c51e1d006e0ab8006801f041400d8005001e240200ac53b2d9d003e04380090762003c1d7848f003600141bc80231de20dcc9dc89c51e9a0b743fc88290bbe2d4a007c48f010e00241d7801b000a003c00a93c3011e0184023837900464ee42e54047800a240200ac48f010e00241d7841f00e618e4023853529462322007c08700120ebc24780150efe03cc29d841f234e1fe41b4800f045614d443d88c881e7159c04383b50012006c0028045011e001c48082510a6a452429b9240811f4f0c04380090762123c00a8005011e2714778800f015a03947f6408f9052177c80840878ace123c00d8005011e102c2e787a5278603cc4808023044a1e7cb3693b916d6189c1da85ff01fe143c0438fa881ff172c0308fb281e7) (q (ReplayFast.packedGroup 6 0xcaa053c6df089a17a437885fb26ea190c36e86190f2e02fa02cc1190236010401284950af6016401080b7020e029c270881b0dbe02a2053c11b00b2008408c8041020e22ca02cc11b004a15ec233848b0ad2125408c80410226032c0d780a70e760c143648e3b06860a6402c859707a2188c0554059802e04bc27c81290ee60f8c3c980588157046c24a80a7060a22ca053c119023601040658017022615a401280a71e2238ec1a18eab05220a6405580912e5a189c048811b092a0482055c017035e046c012857b08ce12544148d050f5e290c2cb8979025e0d1c1f740a78236044c24a80251e1e029c09685d512f202a60d084cf0155029e08c811b0082032c0d083fb147e12547878017022606bc012857b08ce15a42cb83d90962186430486110ee628e43e88979099e02e2032c02509c21ccc1d880598c5e00e2022c4e1116500e61cb9279077a4a22012c4cb0072125401280a7008a01644bd8ccb040601940564059814e016408884cb004a125401c80a9040602b40638065266e22ca054c0a7099602a42ed85ad0bae019408740a9808a029c02c8111099600942488567092a00e42ef84410616189c07c80a91c760684055c0b92ada1e6a054c0f9000e094c7da924f044a0ddc2869148808b029c02c84cb004a159c24a80390aca0d5c3c080ab018e176c35c81c70826011405440c7840602b471d96491f6902ae2b2878101562d62056c72708e102ae02c8357014e044426584910ace125401c842706161ae40e380f9082601140c9822510de2e9c1ed40a780b2132c01284910ad2159c24a871500861cfc3a08e3b000e02ac0538017015a031c220830b130a071c07b8f0b1382104c32696370e86064c18f9175019a05ec01f90fe818f02b4053873916b102b605384cb00b212543a08e3b000e1cfc012808b04a63ed44ae866f0616096417a40a78996016424a87411c761cfc021808d011600e40568fb52a5e257403980a6815b02ac01284cb00b212543a08e3b000e18b439f80430e2a00e472f8441061610bc78582792d1e1934209867f075a24a418f8e7a815700942658059022212543a08e3b000e18b439f80430e2a12440458039096616740558e5f06162574785864d0cfe24a449393650e1e2bc491e90931422480a055c0590b3a03043bb84cb02221254021803901ea029e18580e080b3132c24a80a70e821cfc02180590922159c04680390afe04642d58161238a005c39c961912fe110418580ff130a03dc374841306e245d2053c059004a132c2488495007215fc2d58de904061c6c39380d3249d016604680c7014e016403986bf0071016605384cb075e009401c80c70e4e02ac259856700b610c405685110bb616c4021805908064a32056c0390862132c2b38166814f029c01280c70996159c185956d0c9e0464b0f8419082e1e6c0b980ad02e6064c3578247227902b62b386af22e9029e0128039018e1c9c25984cb0ad202b400b80a70882265c2f240ad804a00e40638727015a029e05385da815b132c05584b3092a110418583ad015a104c021873f101e10ba063c0ab0966132c2b4808d0072016c91880c701be0ec41d680730826203c4c2805728fe494206fc4cb092a031c762873f00861c5401c805b092248c405580250ace023408c91c501be03c4ab6864f082e05cc357914881e30ebc03980e18ada21ca06fc31f002e1d2c3a896190682193400388e31f6a0336316829c818f132c25980ab0072016c91880ad089a15a424a80cd0aca0d5c3c0938708e22a9406340cd899612cc055803900b648c4056844d0ace1254ab786df01e21bdcb48830b2ada1e5ca2a817308e20382056c3b1075a104c21f86b907ee1b7a055c025099612442b484950072080c3a081a1109e2b9402d8701096610c405580ad019a088c9558443053e1bb400340cd819a0cf434890fc819b46fc14f825304fa318a056c4bd015a2c3c14f8995000d02b619e8691220d02ae07e80ab20a2228c11180070886414a055d0450446411c221829f0dda40a2012c4cb0922125401280cd249602ac2698741121e37a2055c0250156132c24a808d0232037c021873f238a02b439c80172c3203dc07940ff86161ae4374841303260dc477687de81e7132c2b3849500724b7421880f281ef19ac0238259038e0ec2079c8b50d72104c7da8192815b009426580df092215fc2d580ab011a00e4218805901e602b202cc0430996159c046803900b21e6c6e880730ad903ce2658491004a15fc2d584950e7e010c2b48567061610bc96e830b02322064b478413044e0624b7140df89961244012857f0b560334055803901be1b7c07896910dee07b2078c3b1075e028c2ef40df899615a401c856501be10c406340df802e17942ed40cd804a132c24a80390e2a080c925871f25b2037c259844d0862033408c91c503de19142f9889281bf132c24a80390406492c012871f25b2124438a80d38afe16ac2268085019b0d5c9c340258996125492584cb092a00e401282030e2a02ac046871f25b20194062c3af00e622ca032c69506161e8c773875910361b62012c111099612540329089018a0c2c3138025019a1bdc0778cca819b03e44324025818a0c2c26584950222019474a9089004a02ac2b4856700861cfc3a08f0b0f7a248471d94b50c0e19ac83f9079214e) (ReplayFast.packedGroup 6 0x5c741288033016645bc0118f5280630604016818d21664524041811d00fe00ac02f80fd22da145c12f814f22de0cf412d402d830200b40cd916a805b01fc09b8083093e1264005802b005a00bc480971d0c7a03f41d784e1099e046c7a29435023a0e542e281930ec218cc929805d242900be31e80530b9a16d43ff8172805b04dc041835106ea0dec00e802d2e3a00bc018952b032a3aa405c9664803b0dec1ba81370c7a2404b3280532a56007450680350b2204b405c89ad0506045a01ac83d1daa0014236400b8016132a016c0fd008e482c1809214801701fc0c0802b0106002c01a811d0152020c08e811b00be00dc0de8761016e029c1a88073005a012c4808046814f41741d740358016123c03f81810056017c45c80a901560ebc1a880bf22c244f40538035008d02fe1d783510762123c04188f706ea1acc05f80c7008e24041228f150171011e02f80fd008d031eb8e80351e6e02e205fc3b1242e3bf405c8901087a397c665868704b102e64e68e9e816f063486840b381fa022442993892292458489e8033073a04e402e916f096609e440891708157159c04183b9006f123c04180fd2292458489e80a7006a0174044818d19b6214c85993bb271200dc0a740a98016020c054830b037d02a60c0807f001614d48bb91491d82020c24780230056017c07e94f707620ebc35983730152001c1288033087a397c66581fd22dd02a638389cd0289029e8a482452279002e2b3807f030200ac02f808301fa126c05380a9001645dc92a92df02e601f412f835106ee415490b802f008d02a62888777023604741ca80e304de032cb4883ae801715a404180fd023a3a040a7884f00fa45248b7916d0446002c0c691732e3a2bd4859407d8ad23a040a785670202192c03e40a78106126c2b487411d02047203fc1990302455c041811b023a1d844764047aa9e250201dc1792d3d00de18f8341067a001c3eb82090c6e18d496d848f255500ae0159003023604740c0818d22c61d84880402b811a00dc93c80c50056125495b803724f2490401d8247240e00942bd85690ace15643fd8f491e8e138440d84cf086e235c163871d257500ee01b9279005600942bd85690ace023401d916302f64404047881b099e01fcad592bf257a011c0c9408f875e01cc5ac407f804a00ac01d916302f6440401b92790af615a42b3881b099e56ac3cd92bd008f55b41e3403b804a00ac2bd856710aa00ac2b49101007332ec09e8b64806f00ac012857b0ace063c0c1910110aa458a015d2b5005602344138363006e2264092807e806f023c95a402b80564adc24b92b50116490401b92bd00720c7c05383530ebe110ca1d8fb52202001c01d80cd0e3a1c8c95d80472571029e93c818b032e458c880851b01d900e601b92bd0e8e00ac24b8647004a1dd43bc84550bd21bc42ab88b10c5e49e201bd2b5006e00e493c83ad06f6023e0c29162806f00dc93c8039833a4ad201bc02b256e4ad4314808b24820d4c903943b048e1a04494892727121c3c50890950222412c01b8191000e0cf4880402ba56a009424992a3005602ac880808f240e029c0548039000e236431f82bb067e253c18f92bd02fe458c05692bf286a0dec27083ae815b1d14b9f408fa56a124c95180ab2202140401e802b011a022c01292411e8e594c4cd866914ea05047a98007257209fc04740ab804a00ac24992a3256a022c7a48f4708ee54ac00381f10c6e02a416395012ca6266c33492bb257e05047a986570762236c95c831f257a1a3c27f87450ec502a601584932482481c11d80a6805702b493c8493004a02aca5e802b01524aea055d279015a02ac95a8cbb03161c244128523273e458a056d27924823d1c0af81a4805718ec01294bd092602ac65d80ad0cca51e472087470e6a02cc0158275022502b641292b501161e1c66181970736040a055c49725464ad4046802509fa13fc28092bd220252f495d80a9155a0a2c9db8103198502a601292410de2155c3e292b90e3219f2053d2a3256a02a488080a709fa13fc95e95ab0de2236a053c0a7000e125c01292a3248209b413c827d04fe412c95c8111277618e439a88fd0346131c41389a72a82116c39b8c6e8153029c0038497004a4a8c95a924102661404136827d04fe412c95c8111277618e439a88fd0346209c4d3937718dd029e24b92b52a5601fe0c891008073490411d8243000e49e415d952b067e440495e803d0a02474a001c15d023604642ea8395004a022cb968e750922124c16d86070c22340c2e684810b12000c21b83a704d21464b32809904ee5cac01c400382365cb4309815d0baa000c0028b588007046c24883952e5a181c2e684810c22124c012815d0baa2a3403f844d0aae000c370407fa9ea046c73a8015004a1cec458403980b2010439d8119000638ec09040038b12046439d82990236022c7ed94b50d46000c45b882700fe0adc25784970a3247043858039028618ba020c0590232046c0208017014e38ec22685fb03ea15ac41285e701225cb409040a78082005c08d80251e1e37a40538829266e25e2053cf0f0236005c01287fb099e0244313957317862f945eb8be31716036c5a5404180b2046c01287fb0232022c0208957004202640838899014e3c3c4bc84cf2b1e55cc5b18b7717862f945c58b4b01de)))) (q (q (ReplayFast.packedGroup 6 0x8ec3f4974f259d00e624980250de2133c9e192cf09be426c08883650382086c2288b8e802b0074249801b005e4a94924802b007601ac3308039004a003c1d883af063e0d4400a88292786005c9679569055a001c043823b0c6e00fca5f4015803a023401283af00e600bc00783d5003614ec00a841f152a4f4c9668ee701760152017c01d004a124c046800f003600bc003863f2cea085ca958443286a4f4c00b852300ba0ebc00a882880bb003c00d84cf012255b404e882701260d8c1f080d9127e4baa017c03b003a0094007805f005e0dec1d784cf1f1500be007801d0076017c02e8493011a00ac017923d24a626ac28084ff09fa437c1529250805f00ac01d806b0cc211e4473888b003a0094007801b047600bc3948351075e133c41393c306c6064c975405f80ba006c02f877f0aa6330c11d945680bf0174015806b0926006c030807d28f2017c1a8802f047648f427f925080fb006c2a981e724a50186035866108f223849b2849300c2215c956406180d6198423c88e126ca124ca1a862500be0d44017823b042648f202fc3af0a7a3e2a02ec493003600ac2ae852d0a560174081859b22c250d411d863904da09fc8b7405d8aba14a402e8173075e209404980d880bb0234045837b00e6494ca248525047604b44258cba807700e400e801b2416017c02e803b000d0176a95805c80bf061489e403b8926480c00d920b011a003c015805f00761994413836280bf124c901808d0076198c436815100bb0644868403b807e47a49ce93b92426483c27f827f07ae0c7c192946321a100e600e8493011a022c00d9501133604dc02f96530aa6040c0a081ce803b006c0059005003a06147d4402f8cc20d7a00ec01b093218f4007800b005604dc7e8866100d60074265802f000e240401c84790a5205cc74384b8807301ac7f288e111ce4e244458aef0e520a9c80580f90502133c80483ab04fe18c418f8204803b00ac005801b026e3f44035866109320d441bd801d00c20d7a007c01b001600ac01a849f0932132c01b90050e6a1ccc804900b09be3e240078191030a3e543b08fa8801f402c45b83af0f6639547f2802d01fa3e0401c8c79067a0d0419c80070076240400740399fca03f409b801d1fa201ac2164037a00a06747fb40358036023445b803500460ccc039867a806b006c04688b70189008e046928328820d7409293b70ba2226200dc02b0016008c01a8fa9006e006c7fb85690ace017408d811d012e05ec7ca804900e600e40a680fb06160ec202ec02b0016008c01a8fa9006e006c7fb85690ace15ec08e817b1f2a0124137814b007305ec7ca956d067a073c29b900f06f224045ac403787220dfa00dcff71f52159c08d803702f63e541d6833d0186006a01bc0370f36064c8074037a94622cc267905e806b008c0128035007200dc02e84cf29462d6202ec5670f36064c946805d22e901b62ff8bf680bb0ebc18786d117f900de01180350072009424a85690ace00dc02e84cf294622ca02ec79b00da4a34929917525ba05ec129805d221900de24a81a1075a00da036cc35044e1b440e58c43188e04f42ff90b3229245b48ab825300bb0cf40034039804a159c19986d1099e1e6c01c8193044e072c1794039830645d201ac0250af60234011826f006a0e4433d881b2ada104c270814112b24d040d08b6f2e5900d601a8025011a15ec13788b2806f59fc1a74035804a02342bd826f0ad2206cab684e102820684b3f8037029600d201bc4951f6a5cb4309806d1e2100d6012956d0af6206c2b48047045d008e2b48567004600d402e80250af6215401b803921dd00de011805d011a159c012857b10aa00d42b48037066605cc2e98839261e024c2678428806f09bc5ac85690e0655b401b405d94ae1eaa01ac023001600d4003834f092a06ea01ac0230ace002c016803500ba009404684910af6226442a812b080a226c12e824723f6017c0b98381016255b4459405f81d601cc112405d84c23fda01ac567092a2e7c03d8e432ca603ac30640238ace002c016802b0046125429a819f006a017448040358ace067c24a802d006a017608e8053817259da01ac567033e125429a8fd100d6123c8008fe5000e1db408e811b0ec23e54019888312821ca41a8900b075e029c3998878806718dc9b293890f52539a011c0230ad2159c01980250116023444c857b024a00d40b983771f6a023c023c81b074e00de25a83c70dc6442a01ac4670af615a42b380eb00e608e41d78fb50d4e024c2678cb9174e33046458399199d00ce01185690936047434f801b011e01f406880318126332a011c0010ace002c016819f00460474012808b011a124444c857b08ce1a4c01384d3025a068419b80a08047159c0cf8022805b06c40d781131ca5008e71d81a10096159c4e689ad042e02643058609019644b400280eb02e655b4047400b8056020c03f800b005a046c08e80230062126c03e81a7035a06f40a78101139a2832018c083023601d408e85670a6a00c402595112cee186c4e684352a4100c6041811d02361d8405b866103e601d405280cf00be03f4b8e89010112011c429885106a21c3c9e6817515de11e4a00811f0b8e1bd42548267012a23ec271805d0c29008e005802d00fe0604015805f010603f48a4818d216600c4247952b000e) (q (ReplayFast.packedGroup 6 0x6c010802d02361ffc01584b0805b16d42458000803b004c0398313104a14440d688210da20f041e883af0b2e5bfc27c870515f9006e3ff801b011a041a00dc01d0ffe006c00a811b01ce0f3c000401d8ffe006c00a8781104a007401688290586528c99b88df02ea038c4de8b4106f61e3c08986090ee6048a016c7ff0036005400e85b501d60d5c07c8059168200ae30894e5000100763ff801b0f02209428881ad003a20a43d6872b0b2e1da427d401d8ffe16d407588250a2206b416194a30bba244c4f98174802b1e043ff88250686003400b800f0029006e368956d173a05d200ac1ad105215c42ee400f8b6a1e043ff873100b2038c0738113154100361a185b50f021ffc4128511035a00342ab87350e6202d402c80e329ca26f4089869e801b1b7c3d683bb0b2d002e0d685110f5a165c412814b0b6a06843c080eb002604b48118081092a01c2003c45b0ffe10e40a0817280071264412881d072a32a2000c003030a006c00584970056000c034800124924b2c0c1817b0ca64a0c88194011d4a2394003892f04a618b433f81a90e3a4b3a005c01b0006054c01580690002002c00690052492124c0c1817b254a4a0c881952b000e003c081815b2a02482c330823b01ad003e003803f0c6e11d4470936527122bc4a7384b309fa052c18f820b04f227042a0400d830a000e00d88270016000c0068fa90f7645ac01a81912166003ca95800700be44f4a80803b0081003e001800d003645ac0c890b32292000424b916d1d4a001c1298cae801b000400d802b026e0034924920b0cc201aca0088e711ca222c497800f2596091c39492cf03521a0a007c00d0036002c802808d006a003c44c8125220600040158137241601ac330940111ce222c4709365249200b4249819f254a00f400a8111003a001c11d8032803b4a94221803905762934968845108b9005692481192136014c74b81aa801b0644006400f904e132c3ff83630a5e0ebc2678f8b0a990036005800d023604743b08f94801b006c2dd808d001a049419381131132046417580e30ba20622006c035003604dc000802b21be4344330806b28022384a08800d0476091c00391050c7e110c24982bb286a442c87d831f015a4432006c0010056006c09b90d100d61984a0088e71116437c01a88270996035c577872906a20a9c884948f06c6003488640038036132c005800f00063fdc9418035006e5102001c01b0996002c0ce9005006a00dc43840018036000c00a8001001f455c0ce916a8003005400d88270f76000c000800f005600743ad80eb024d00762968183250500560058003002a003c00d802f006e0074a209282806f023401b8825276d00de092808d01164caca249463276e0a2cab683110f2a20a400b85b6805f002c001801b006d00760ce88708003002c001800f003600b400e8017005e125c24f8eef069e599404580010c9617342da80512a8a184c308866f000a1b641e140519e7e092c12e9042805f0074001801b001600b401780511c6a1c5c0ce802280a3000400d800b005a12640288b9f2cca01ec3349544805f0074001800b000e06ec045801b005e594c00d808b011a266c223802102ca008c127840e807703acb2982d508b100be0038b9f047a008a00ec0030036002c017803b0072001c127801c807355a401c403b80463fda01cca0d093100be00d8497141a0d3a00ec19d24910056012901100b63fda001c003007600bc00d8015093e022c7778497001e007428888250b6a03ac40e82390aca22f407c8fb51e1e17245d392e0803b006c00e882706c600ec003802f002a003c02a80f900ba3bb409b8103127e00e4967405d805e003c02a800300ba332c00d80150de200bc007805501f2125c00e8003104e0d8c787944502321ba4020405d81f21e0c6558241249d015600d8015003a209c1b18eef00aa006c00a801d0076001c41383631dda04dc02040558036023c0a081730083040c2224003807601040018091261a0ec2001c01b002a127c01d8041053e27740888623005e125c00780f900060482020c0170036005424f8eef092e003c32185cd00aa044406087ff03de010202ac01b002a00bc01d84971dde190c2e685b5001e0154135881680ab006c00b849f004a0a6c21b8828807700bc00e801b002a127c012808b1dde125c007800b005a599475284430c96283419685cd002e16d402a803b27ea009a02ac0c1104e1484546403bacca0cb4506864b066e248c3f284f1054203e438989b50cee142c001402f8036005424f80251dde133c062401d8036005424f80251dde125c0079501003a00bc1d883af06a20dec01d87e900aa04440518509141a190c7da835880ab006c015886d134e198403582291112239423c852d03b6137c8b8403b804a54044148017141a3ed4047402f803a006c00a849f2a0200943fd8eef092e003c01584cf104e00bc79a846906f61eea017c02f0b9a17142da879b2ada05041bd82191f6a00e426f84db094627245d3890d18f500e60c29170805f4d242e28ee2803b006c00a849f2a0200943bf87fb1dde125c007802b01fa4924965920b00d6091c0478427099e0074967877126921734240401d848e1c7432d4015801e006c01580fd003a009401d806b005e492401c8015286a199431c863f05524b34003882904fe) (ReplayFast.packedGroup 6 0x1c00b8507001a1b343cd810b00ce0074a95814b06825bfc0578ed5000a064a00ecc790262123c71c4017846e27041b74011828207aa003c00705290026004848d0001002601280170002022c004937500060074008801f16b1004600e800300210076000808b00124dd43088607091616ec24380250006136400e83c28013000424580030a0e1ffc2e8847b0012008c01583c32ada0fd401284cf0aca160c2cf808d011655bc2748799157a2ce40b7937f15fa50c421a80268057008c00487ff0aca160c2c08507000211ec045800316b225e478786df2a8a01447da828f0ffe160c08a84488047009400bc00300890026000848b004a000c00b84e11152002200bc00109161ffc012800300462d644bc8f0f2cfe0d3c00b8fb4804717443ff85650a0e000c26780570dc655d40018f0f0dbe024404d92e88043000c08d918b0239007e30980050899007636c840d0db5006e31c80030616157c3a4801f082a4d540e889a4802f04dca808abc802b000c45940138326003e8ba830f00d9002e08d85cb09ca0002001c003001a1ddc00587670086133c99b800f1b961d9400980c105be0052009c00b0086000c00680730eee133c0078dcb2946141c161817502560d5c07589250ece2074412811d06ca124419983af09a605642d481c9045e32442cc400f80060034039800b266e1ddc26780430ece30142ed800f002600541b283af0b51005608886208027000c3bb800b099e010c0759489000a0d22007c2e90ec9002e0058003001a01cc3bb87fb104a003c0ef86c11746532c5e8400f8006002c28388408017000c40e8507001a01cc3cd877701d6002c07c87330e6210242708403001e000c006850708b614440d6811b023a126c4de84c5002620840f483d129d1004e40e81a108b620949db81768017000c3bb881d0ab21fec28388250016136440a809311ad002e00580030a0e0034039879b01d607e42018715001e046c07380fd04620ccc1d792391ffe3b84900400f81d601dc64d400b8006141c00680730f36002c2018333075e4a7a005c00b00062074283800d00e61e6c0758825102a024c1f0868d002639d424a922b048e4bf2005c0030a0e0034039879b001649b440a809307c1003604686b680171e6c61a926c8007002c2b280eb0006105c006800f01f2133c3d2853d197a20344f4958c801f010c45b84e12d1e10bc32781a0801b000c20b800b0aca2094006800f0026047437e801509c21af4b47864f28fe0f1c25a9120802b000c00680308027024c44f8024801f003400185ad012603ac007802509c22e9a007c00d000616b404980eb023a003c45b8ba6801f000c37e86d100162094288856708ce1104b4880470e85003600185ad0c4e038c5ce800b001e004c08e800d002a02f400b8467009a240200bc00301d622dc07240158006004c08e862701c6105c07580cb101e0392009c00301d6009427080e4801f000c2d6862701c6024c368800b104a003c012808d08ce138403982d7276e0f843cd912303224bda007cb9d0da203ac08e86fd0c0a003400a815d2ca611ca006c11d0c4e038c5ce84170da220940d6804b2a7e38ec16b80cb2c6a06844e693408007002c2b2800308ce009408d811d002601cc05e800f001a1b7a00ac015048a09448cc40159f8608ec7ec400f8016000c2338025023a004c03980bd0096046c0078761037a1594075851103420054a9b837b06ee1c4400b800d801a000200bc0f90ea6013c2e4401580060684009800b0b0206b441280eb0aca119c012811d0236038c00781bd0ec201cc02580bd002a396c1ca8567298a0ceca728869093656d455687730d6618640868146802b0f1413b8ebf05f2534a009c00b0006119c012811b023a003c3b081bd01ce038c2b385650b0203ac0d6874302ea04ac00981a107e2005441680f90f361d4c61a855b0bb50056021873d0d3a0432009d4b50705003e410841d075e002c0018467004a159ca518821083a0ccc007879b186a06048af400f986a1f52006c0250ace120c244872c8007003c001800d075e0acc1999736801b003c19983af0045000e00780eb104a0034021933701c6000c0468333075e0b5c0e18331092e11b40fa8ee72886176a001c00f001a4cdc021800b0aca000c08e81c30ec235d436f8013028e063446840138016159436f814706463e62007c99900e658e40468360801b14441f2800b0aca15f40758825001a058c0b4889d075e0ccc0078083011a52e44de81870232188c2e080a5079657847bf822f08561234032400f8236158408e400d904a3a1c9db83af186a1e6c199800d03224a5a006c79b0041002e2da8781104a14440d6801b0342052c1a1800b001a005400780170da2024c755956f12260f9c18a8eb50b2d002e2da801b03420d0c41287810ffe004c52180730f36002c2708557075605b4371875d186a077c18692a0801716d43ff801300e6006c0d0834314861e6c412814b0f023aac00e801709b2002c1d5816d057a008661a90f8803b1e6c412814b1052024c1f3831507c2449200dc7810a2206b400d802100260c4c016811d0196005c1fd802b148600744148417261e1bf499a8f13139a0f8caf78a3e803b00ac00d8013004200b408e80cb07f601cc3c084e1005e018c1d78f4b003900be28881ad147e165c096801c8057))) (q (ReplayFast.packedGroup 5 0x2ef42ac8802803b001c00580010da2189c03a8175025607745f08423107206b43d784cf09da005434d84f300321d0c186831b0dbe10ea00bc007001620e431380cf2c72005c26784ed002a17bc00dc011172d005e5e28013094a141c5de401380162f845e28be91b9a2e8a003c00f000e206c0008017000e004c06e401780022cf40008b2d0002005cb2640198ad61a6200bc00f0016000400b88f311d6001c16186d10c4e06b426788c50f4a19ac51484190f5e004c5938b37167612fc05285e107ee56f4416962304f654b4b5383df06f60a8c196831c802f003c0008007099e23140098627019e1b4437287a5164e56ec2e383b50a8e14f200ac4cf01a9004e00089170002004c59184ed00020064571883916762cf400b9639166600542b48b31110a55b458b4019836e000a00ac00f1005004e00a80130002116c34c8b3c802f002c0008017166d00560058001166e000c0098839002a005e3fe8b3a802b000458c800f0002116c3ff85af1666532c598401380022c8a008c41103ba2f44000801103ba004c042964f17c258e4356844a802700040088885076a58e4a1640118022232c2d2813f07da05f419440118002169409f83ed082e07745d1832913aa2c0418d400f80021e12006c0012c9e20e4a10400b800200340058154801b5084005c00100161fec0018819102a1a9c41c8417019215ac32780430dc6027c2f0846527c240f2005c0030012206440a86a71072138420b856b0c9e010c00086e30192138404f85e108ca4f8481f4009a842001e00081548007593c000c0010006001c0218009002a157c27088b70f7a00942df8021013a123c01480188013001c011811c800f00040018007023a009400a84cf01f24d2c10d81410a0e01bc4b78010800f00540008003000e03e49a582a7061610540a08091284a00240888f7304e2255c283806f02e6003400740098002001c07c814106164d2ca128091054e000c00488270016167c28382950aa1002e0018173001a17da004c001000e4d2407c874901224d5418581412696509419a82a70006159c0b9800d002e002c0028cca800f000c29d8357099e14f43d286f709da16bc36f8025088223dc00b40018012046c08e80970006001c07d80790001001e00a82a70012000c18584cf066a05040488007003605cc3cd800d002607a4ae5814a8037046c08e80970ace141c2fe80ca8027002408e800302e61e6c00681e902960d0400980492dfe270476a800480271e6c008c1730025003600182270396158c62340078122050419a830b0012046c0748011003658a41e983c5280a138426c84cf0012047408d800301fa) (q (ReplayFast.packedGroup 3 0x211c7a8801d17a1001e00e8bc48003001400680010012001c008c01d17ce2fa43fe801a800f00143fd84ed002a17bc003400b800a1fec00b40078026002c0088006801b0034003400180020ed2007c00f118900760ee80068037002c5f04017801e129a002c003000a0022009c00703ba2e5a002c007001620e40ee8013000a13b426780190fd6006a002c0070002002c00981dd178a20e45f38be10c4e033c36881ad084a21145bb878905fa005c00283b3196a180c68a8f20802f003c00083f7082e1b4431381ad0f620c643018efa8027001c000800f03ba005c1da8bc50c4e033c5d1801d00262fa42bb84a5115a) (ReplayFast.packedGroup 1 0xd0002116c0054001800a004400180050ff6002400786e50f4a1dfc0428001000e171c31386d10032033c0a995bb11ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36911 : (runProg 6 (evenMask 217) (s36911,get4 s36911 0) p36911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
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
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h40 h60 h76 h78 h80 h84 h88 h100 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3268,(R (R Z6840 u40 40) u104 104),(R u1 Z3 1)⟩,⟨Z883,(R Z4256 u84 84),Z7586,Z883⟩,⟨(R Z1552 u78 78),Z5208,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2498 49),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z139,Z3498,(R Z7107 u88 88),Z139⟩,⟨Z1109,(R Z4623 u103 103),Z7703,Z1109⟩,⟨(R Z1817 u103 103),(R Z5347 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2652 u36 36) u60 60),Z6106,(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨(R u16 Z355 16),Z3710,(R (R Z7257 u40 40) u104 104),(R u16 Z355 16)⟩,⟨Z1222,Z4804,Z7847,Z1222⟩,⟨Z2151,(R (R Z5478 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2820,Z6422,Z2820,Z2820⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R Z3980 u78 78),Z7386,(R u16 (R u12 Z570 12) 16)⟩,⟨Z1403,(R Z5104 u78 78),Z1403,Z1403⟩,⟨(R u109 Z2316 109),(R (R Z5635 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3011,(R (R Z6723 u40 40) u104 104),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3305,Z6907,(R u65 Z28 65)⟩,⟨Z957,Z4314,Z7619,Z957⟩,⟨(R u93 Z1593 93),Z5249,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),(R (R Z5866 u60 60) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3545,(R (R Z7151 u40 40) u104 104),(R u65 Z239 65)⟩,⟨(R Z1145 u88 88),(R (R Z4684 u60 60) u124 124),Z7730,(R Z1145 u88 88)⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5385 u84 84),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2731,Z6182,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z408 1),Z3767,Z7287,(R u1 Z408 1)⟩,⟨Z1316,Z4855,Z1316,Z1316⟩,⟨Z2185,(R (R Z5518 u60 60) u124 124),Z2185,Z2185⟩,⟨Z2851,(R Z6480 u88 88),Z2851,Z2851⟩⟩,⟨⟨(R u12 Z589 12),Z4046,(R Z7501 u88 88),(R u12 Z589 12)⟩,⟨(R u12 Z1427 12),(R Z5133 u78 78),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2333 45),(R (R Z5695 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3051,Z6766,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3327,(R (R Z6984 u40 40) u104 104),(R u65 Z62 65)⟩,⟨Z993,Z4396,(R (R (R Z7652 u40 40) u88 88) u104 104),Z993⟩,⟨(R (R Z1657 u80 80) u88 88),Z5294,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z5974,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z289,Z3593,Z7204,Z289⟩,⟨Z1187,(R (R Z4726 u60 60) u124 124),(R (R Z7775 u40 40) u104 104),Z1187⟩,⟨Z1949,(R Z5404 u84 84),Z1949,Z1949⟩,⟨Z2769,(R (R Z6262 u40 40) u104 104),Z2769,Z2769⟩⟩,⟨⟨Z478,Z3824,Z7328,Z478⟩,⟨Z1349,(R Z5058 u78 78),Z1349,Z1349⟩,⟨Z2221,Z5558,Z2221,Z2221⟩,⟨(R (R Z2892 u88 88) u104 104),Z6554,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4160 u78 78) u103 103),(R (R Z7531 u40 40) u104 104),(R Z771 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5167 u78 78) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2384 45),Z5742,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3182,Z6801,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3385,Z7055,(R u1 Z99 1)⟩,⟨Z1009,Z4528,(R Z7673 u88 88),Z1009⟩,⟨(R u100 Z1750 100),(R Z5322 u84 84),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2591 49),Z6038,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z325,Z3644,(R Z7231 u88 88),Z325⟩,⟨Z1206,Z4779,(R (R Z7808 u40 40) u104 104),Z1206⟩,⟨(R Z1998 u40 40),Z5438,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2785,(R (R Z6371 u40 40) u104 104),Z2785,Z2785⟩⟩,⟨⟨Z550,Z3873,(R (R Z7354 u40 40) u104 104),Z550⟩,⟨Z1380,(R (R Z5083 u78 78) u84 84),Z1380,Z1380⟩,⟨(R u12 Z2255 12),(R (R Z5578 u60 60) u124 124),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2969 u60 60),(R (R Z6614 u40 40) u104 104),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4196,Z7556,(R u16 (R u12 Z790 12) 16)⟩,⟨Z1500,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1500,Z1500⟩,⟨(R u16 Z2448 16),Z5807,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3233,(R Z6818 u88 88),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3278,(R (R Z6858 u40 40) u104 104),(R u1 Z8 1)⟩,⟨Z907,(R Z4280 u84 84),Z7603,Z907⟩,⟨(R u29 Z1564 29),Z5218,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),(R (R Z5847 u60 60) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3505,(R Z7112 u88 88),(R Z164 u36 36)⟩,⟨Z1117,(R Z4643 u103 103),(R (R Z7708 u40 40) u104 104),Z1117⟩,⟨(R u100 Z1852 100),(R Z5358 u84 84),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 Z2666 100),Z6126,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R u16 Z364 16),Z3722,(R (R Z7268 u40 40) u104 104),(R u16 Z364 16)⟩,⟨Z1227,Z4815,Z1227,Z1227⟩,⟨Z2159,(R (R Z5491 u60 60) u124 124),Z2159,Z2159⟩,⟨(R Z2834 u103 103),Z6434,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z574 12),Z3991,Z7395,(R u12 Z574 12)⟩,⟨Z1409,(R Z5110 u78 78),Z1409,Z1409⟩,⟨(R u109 Z2320 109),(R (R Z5647 u60 60) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3023 u60 60),(R (R Z6740 u40 40) u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3312 u124 124),Z6949,(R u65 Z32 65)⟩,⟨Z962,Z4336,Z7627,Z962⟩,⟨Z1617,(R Z5260 u103 103),Z1617,Z1617⟩,⟨(R u49 Z2524 49),(R (R Z5870 u60 60) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z256,Z3551,Z7167,Z256⟩,⟨Z1149,(R (R Z4700 u60 60) u124 124),(R (R Z7744 u40 40) u104 104),Z1149⟩,⟨(R u45 Z1886 45),(R (R Z5391 u84 84) u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2743,(R (R Z6202 u40 40) u104 104),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z441 65),Z3794,Z7307,(R u65 Z441 65)⟩,⟨Z1330,Z4874,Z1330,Z1330⟩,⟨Z2189,(R (R Z5529 u60 60) u124 124),Z2189,Z2189⟩,⟨(R Z2861 u40 40),(R (R Z6504 u40 40) u104 104),(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4128 u78 78) u84 84),(R Z7507 u88 88),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5140 u78 78) u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2337 45),(R (R Z5705 u60 60) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6771 u40 40) u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3335,Z7000,(R u65 Z66 65)⟩,⟨Z997,Z4415,(R (R (R Z7660 u40 40) u88 88) u104 104),Z997⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5304 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),(R Z5982 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3613,Z7211,(R Z297 u78 78)⟩,⟨Z1193,(R Z4751 u78 78),Z7796,Z1193⟩,⟨Z1967,(R Z5411 u84 84),Z1967,Z1967⟩,⟨Z2773,Z6278,Z2773,Z2773⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3829,(R (R (R Z7335 u40 40) u88 88) u104 104),(R (R Z507 u76 76) u78 78)⟩,⟨Z1356,(R Z5068 u78 78),Z1356,Z1356⟩,⟨Z2231,(R Z5562 u103 103),Z2231,Z2231⟩,⟨(R u113 Z2927 113),(R (R Z6572 u40 40) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z776,(R Z4172 u78 78),(R (R Z7540 u40 40) u104 104),Z776⟩,⟨(R u93 Z1488 93),(R (R Z5171 u78 78) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2394 45),Z5746,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3199,Z6805,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3452,Z7061,(R u1 Z103 1)⟩,⟨Z1065,(R (R Z4542 u60 60) u124 124),(R Z7681 u88 88),Z1065⟩,⟨Z1755,(R Z5326 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2605 113),Z6058,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z332,Z3671,(R Z7235 u88 88),Z332⟩,⟨Z1210,(R Z4788 u84 84),(R (R Z7812 u40 40) u104 104),Z1210⟩,⟨(R u45 Z2090 45),Z5449,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2791,Z6380,Z2791,Z2791⟩⟩,⟨⟨Z556,Z3877,Z7366,Z556⟩,⟨Z1384,(R (R Z5087 u78 78) u84 84),Z1384,Z1384⟩,⟨(R u100 Z2279 100),(R (R Z5585 u60 60) u124 124),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z2979,(R (R Z6622 u40 40) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4228,(R (R (R Z7570 u40 40) u88 88) u104 104),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u29 Z1505 29),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2482 u104 104),(R (R Z5811 u60 60) u124 124),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3242,(R Z6823 u88 88),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3286 u60 60),(R (R Z6862 u40 40) u104 104),(R u65 Z20 65)⟩,⟨Z928,(R Z4296 u84 84),(R (R Z7608 u40 40) u104 104),Z928⟩,⟨(R u29 Z1569 29),(R Z5227 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),(R (R Z5857 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3528,Z7125,(R u1 Z195 1)⟩,⟨Z1131,Z4659,Z7712,Z1131⟩,⟨(R u100 Z1859 100),(R Z5364 u84 84),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2687 49),(R (R Z6140 u40 40) u104 104),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z380,Z3738,Z7273,Z380⟩,⟨(R u93 Z1281 93),(R (R Z4823 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2174,Z5499,Z2174,Z2174⟩,⟨(R Z2838 u103 103),(R Z6452 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4008,(R (R Z7493 u40 40) u104 104),(R u16 (R u12 Z578 12) 16)⟩,⟨Z1413,(R Z5114 u78 78),Z1413,Z1413⟩,⟨(R u109 Z2324 109),Z5657,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3042,(R Z6752 u88 88),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3316 u124 124),(R Z6959 u88 88),(R u1 Z37 1)⟩,⟨(R Z983 u84 84),Z4354,(R (R (R Z7635 u40 40) u88 88) u104 104),(R Z983 u84 84)⟩,⟨(R u16 Z1626 16),Z5279,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2529 49),Z5899,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z265,Z3575,Z7177,Z265⟩,⟨Z1167,(R (R Z4710 u60 60) u124 124),Z7762,Z1167⟩,⟨(R Z1920 u103 103),(R (R Z5395 u84 84) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2750,Z6218,Z2750,Z2750⟩⟩,⟨⟨Z455,Z3800,Z7313,Z455⟩,⟨Z1337,(R (R Z4886 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2203,Z5538,Z2203,Z2203⟩,⟨Z2868,Z6520,Z2868,Z2868⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4136 u78 78),(R Z7511 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5144 u78 78),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2357 109),(R Z5728 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6776,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3351,(R (R Z7011 u40 40) u104 104),(R u65 Z70 65)⟩,⟨Z1001,(R (R Z4458 u60 60) u124 124),(R (R (R Z7664 u40 40) u88 88) u104 104),Z1001⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5309,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),Z5990,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z308,Z3620,(R (R Z7219 u40 40) u104 104),Z308⟩,⟨(R Z1197 u88 88),(R Z4755 u78 78),(R (R Z7800 u40 40) u104 104),(R Z1197 u88 88)⟩,⟨(R Z1972 u104 104),(R (R (R Z5415 u60 60) u84 84) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2777,(R Z6354 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3848,(R Z7341 u88 88),(R (R Z511 u76 76) u78 78)⟩,⟨Z1360,(R (R Z5073 u78 78) u84 84),Z1360,Z1360⟩,⟨Z2238,Z5568,Z2238,Z2238⟩,⟨Z2942,Z6594,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z781 16),(R (R (R Z4179 u60 60) u78 78) u124 124),(R (R Z7544 u40 40) u104 104),(R u16 Z781 16)⟩,⟨(R u93 Z1492 93),(R (R (R Z5175 u60 60) u78 78) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),(R (R Z5750 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3207,(R (R Z6810 u40 40) u104 104),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,Z7066,(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),Z4552,(R Z7687 u88 88),(R u93 Z1082 93)⟩,⟨Z1782,(R Z5334 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2615 113),(R (R Z6072 u40 40) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z347,Z3680,Z7241,Z347⟩,⟨Z1214,(R Z4793 u84 84),(R (R Z7816 u40 40) u104 104),Z1214⟩,⟨(R u109 Z2115 109),Z5459,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2801,Z6394,Z2801,Z2801⟩⟩,⟨⟨(R Z560 u76 76),Z3881,(R (R Z7373 u40 40) u104 104),(R Z560 u76 76)⟩,⟨Z1390,(R Z5096 u78 78),Z1390,Z1390⟩,⟨(R u45 Z2299 45),Z5602,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2991,(R (R Z6628 u40 40) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4242 u60 60) u124 124),(R Z7574 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1509 29),(R Z5197 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z5823 u103 103),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3258,(R Z6827 u88 88),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3298,Z6873,(R u65 Z24 65)⟩,⟨(R Z933 u84 84),(R (R (R Z4302 u60 60) u84 84) u124 124),Z7612,(R Z933 u84 84)⟩,⟨(R u93 Z1583 93),Z5242,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),Z5862,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3538,Z7143,(R u65 Z226 65)⟩,⟨Z1141,Z4668,Z7718,Z1141⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5369 u84 84),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2714 113),Z6154,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3759,Z7280,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1293 93),(R (R Z4846 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2178,(R (R Z5503 u60 60) u124 124),Z2178,Z2178⟩,⟨Z2844,(R Z6466 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R (R Z4039 u60 60) u124 124),Z7497,(R u16 (R u12 Z582 12) 16)⟩,⟨Z1418,(R Z5126 u78 78),Z1418,Z1418⟩,⟨Z2329,Z5675,Z2329,Z2329⟩,⟨(R Z3047 u124 124),Z6759,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3320,(R Z6975 u88 88),(R u1 Z42 1)⟩,⟨Z988,Z4364,(R Z7641 u88 88),Z988⟩,⟨(R (R Z1653 u80 80) u88 88),Z5283,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),Z5954,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z277,Z3581,Z7185,Z277⟩,⟨Z1172,Z4716,(R (R Z7771 u40 40) u104 104),Z1172⟩,⟨Z1941,(R Z5399 u84 84),Z1941,Z1941⟩,⟨Z2762,Z6242,Z2762,Z2762⟩⟩,⟨⟨Z466,Z3813,(R Z7320 u88 88),Z466⟩,⟨Z1345,Z4899,Z1345,Z1345⟩,⟨Z2211,Z5553,Z2211,Z2211⟩,⟨(R Z2888 u88 88),(R (R Z6540 u40 40) u104 104),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4146 u78 78),Z7517,(R u16 Z729 16)⟩,⟨(R u29 Z1474 29),(R Z5160 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2363 109),Z5734,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3171,Z6795,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3359,Z7025,(R u1 Z89 1)⟩,⟨Z1005,(R (R Z4502 u60 60) u124 124),(R Z7668 u88 88),Z1005⟩,⟨(R Z1735 u36 36),(R Z5316 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2587 49),Z6008,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z319,Z3637,Z7225,Z319⟩,⟨Z1202,(R Z4763 u78 78),(R (R Z7804 u40 40) u104 104),Z1202⟩,⟨(R Z1976 u104 104),Z5422,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2781,Z6366,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z519 12),Z3856,Z7346,(R u12 Z519 12)⟩,⟨Z1369,(R (R Z5077 u78 78) u84 84),Z1369,Z1369⟩,⟨Z2242,(R (R Z5574 u60 60) u124 124),Z2242,Z2242⟩,⟨Z2964,(R (R Z6606 u40 40) u104 104),Z2964,Z2964⟩⟩,⟨⟨(R u16 Z785 16),(R Z4188 u78 78),Z7549,(R u16 Z785 16)⟩,⟨(R u93 Z1496 93),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3216,Z6814,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,Z7089,(R u65 Z127 65)⟩,⟨Z1095,Z4608,(R (R Z7697 u40 40) u104 104),Z1095⟩,⟨(R Z1789 u36 36),(R Z5338 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2628,Z6086,Z2628,Z2628⟩⟩,⟨⟨(R Z351 u103 103),Z3686,Z7246,(R Z351 u103 103)⟩,⟨Z1218,(R Z4797 u84 84),Z7829,Z1218⟩,⟨(R u109 Z2128 109),(R Z5473 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2809,Z6410,Z2809,Z2809⟩⟩,⟨⟨Z564,Z3885,Z7377,Z564⟩,⟨Z1395,(R Z5100 u78 78),Z1395,Z1395⟩,⟨(R u45 Z2312 45),(R Z5627 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2996 u124 124),Z6666,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4247,Z7579,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1530 93),(R Z5203 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2493 49),(R Z5828 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3263,Z6832,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3272,(R (R Z6848 u40 40) u104 104),(R u1 Z4 1)⟩,⟨Z894,(R Z4258 u84 84),(R (R Z7589 u40 40) u104 104),Z894⟩,⟨(R u29 Z1554 29),Z5211,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2499 49),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z141,Z3500,(R Z7109 u88 88),Z141⟩,⟨Z1111,(R Z4630 u103 103),(R (R Z7705 u40 40) u104 104),Z1111⟩,⟨(R u100 Z1846 100),(R Z5348 u84 84),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2653 u36 36) u60 60),Z6114,(R (R Z2653 u36 36) u60 60),(R (R Z2653 u36 36) u60 60)⟩⟩,⟨⟨Z356,Z3716,(R (R Z7265 u40 40) u104 104),Z356⟩,⟨Z1224,Z4809,Z7851,Z1224⟩,⟨Z2152,Z5480,Z2152,Z2152⟩,⟨Z2822,Z6426,Z2822,Z2822⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z3984,Z7389,(R u16 (R u12 Z571 12) 16)⟩,⟨Z1406,(R (R Z5107 u78 78) u103 103),Z1406,Z1406⟩,⟨(R u109 Z2317 109),(R (R Z5640 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3015,Z6734,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3306,(R (R Z6909 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z958,Z4326,Z7620,Z958⟩,⟨(R u93 Z1594 93),Z5254,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z244,Z3546,Z7156,Z244⟩,⟨Z1146,Z4687,(R (R Z7733 u40 40) u104 104),Z1146⟩,⟨Z1871,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1871,Z1871⟩,⟨Z2734,(R Z6186 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z429,Z3771,Z7288,Z429⟩,⟨Z1322,(R (R Z4856 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2186,(R Z5524 u103 103),Z2186,Z2186⟩,⟨Z2853,Z6494,Z2853,Z2853⟩⟩,⟨⟨Z618,Z4048,(R (R (R Z7504 u40 40) u88 88) u104 104),Z618⟩,⟨(R u12 Z1430 12),(R (R (R Z5135 u60 60) u78 78) u124 124),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2334 45),(R (R Z5699 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3105,(R Z6767 u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3328,Z6987,(R u65 Z63 65)⟩,⟨Z994,Z4402,(R Z7653 u88 88),Z994⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5295 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),Z5976,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z292,Z3594,(R (R Z7207 u40 40) u104 104),Z292⟩,⟨Z1190,(R (R Z4727 u60 60) u124 124),Z7776,Z1190⟩,⟨Z1956,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1956,Z1956⟩,⟨Z2770,(R (R Z6264 u40 40) u104 104),Z2770,Z2770⟩⟩,⟨⟨Z495,Z3825,Z7330,Z495⟩,⟨Z1353,(R Z5060 u78 78),Z1353,Z1353⟩,⟨Z2223,(R Z5559 u103 103),Z2223,Z2223⟩,⟨Z2893,Z6558,Z2893,Z2893⟩⟩,⟨⟨(R Z772 u80 80),(R Z4164 u78 78),Z7532,(R Z772 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5168 u78 78) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),Z5743,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3183,Z6802,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3403,(R Z7056 u88 88),(R u1 Z100 1)⟩,⟨Z1042,Z4534,(R Z7676 u88 88),Z1042⟩,⟨(R u100 Z1751 100),(R Z5323 u84 84),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2602 113),Z6046,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z328,Z3645,(R Z7232 u88 88),Z328⟩,⟨Z1207,(R (R Z4781 u60 60) u124 124),(R (R Z7809 u40 40) u104 104),Z1207⟩,⟨(R Z2001 u40 40),(R (R Z5440 u60 60) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2786,(R (R Z6372 u40 40) u104 104),Z2786,Z2786⟩⟩,⟨⟨Z551,Z3874,(R (R Z7362 u40 40) u104 104),Z551⟩,⟨Z1381,(R (R Z5084 u78 78) u84 84),Z1381,Z1381⟩,⟨Z2269,Z5580,Z2269,Z2269⟩,⟨(R Z2970 u60 60),(R (R Z6616 u40 40) u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z791 16),Z4210,Z7562,(R u16 Z791 16)⟩,⟨(R u29 Z1501 29),(R Z5188 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2456 u40 40),(R (R Z5808 u60 60) u124 124),(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3234,(R Z6819 u88 88),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3279,(R (R Z6859 u40 40) u104 104),(R u1 Z11 1)⟩,⟨Z908,(R Z4288 u84 84),(R (R Z7605 u40 40) u104 104),Z908⟩,⟨(R u29 Z1566 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2508 113),(R (R Z5850 u60 60) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3506,(R Z7114 u88 88),(R u100 Z174 100)⟩,⟨Z1119,(R Z4648 u103 103),(R (R Z7709 u40 40) u104 104),Z1119⟩,⟨(R u100 Z1853 100),(R Z5359 u84 84),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6130,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z365,Z3733,(R (R Z7269 u40 40) u104 104),Z365⟩,⟨Z1254,(R Z4818 u103 103),Z1254,Z1254⟩,⟨Z2164,Z5494,Z2164,Z2164⟩,⟨Z2835,Z6436,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z575 12),Z3992,Z7397,(R u12 Z575 12)⟩,⟨Z1410,(R Z5111 u78 78),Z1410,Z1410⟩,⟨(R u109 Z2321 109),(R (R Z5650 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3025,Z6742,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3313 u124 124),(R (R Z6951 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z979,Z4344,Z7628,Z979⟩,⟨(R u16 Z1623 16),Z5262,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2525 49),Z5871,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z261,Z3566,Z7168,Z261⟩,⟨Z1154,Z4702,(R (R Z7745 u40 40) u104 104),Z1154⟩,⟨(R u109 Z1905 109),(R (R Z5392 u84 84) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2746,(R (R Z6204 u40 40) u104 104),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z446 65),Z3795,(R Z7308 u88 88),(R u65 Z446 65)⟩,⟨Z1333,(R Z4879 u103 103),Z1333,Z1333⟩,⟨Z2197,Z5531,Z2197,Z2197⟩,⟨Z2862,Z6510,Z2862,Z2862⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4130 u78 78),(R Z7508 u88 88),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5141 u78 78),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2338 45),Z5720,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6772,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3337,(R (R Z7001 u40 40) u104 104),(R u65 Z67 65)⟩,⟨Z998,Z4420,(R (R (R Z7661 u40 40) u88 88) u104 104),Z998⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5305,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),(R Z5984 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3614,Z7212,(R Z298 u78 78)⟩,⟨Z1194,(R (R Z4752 u78 78) u84 84),(R (R Z7797 u40 40) u104 104),Z1194⟩,⟨Z1968,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1968,Z1968⟩,⟨Z2774,Z6282,Z2774,Z2774⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3830,(R Z7336 u88 88),(R (R Z508 u76 76) u78 78)⟩,⟨Z1357,(R Z5069 u78 78),Z1357,Z1357⟩,⟨Z2235,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2235,Z2235⟩,⟨(R u113 Z2928 113),Z6578,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R Z4174 u78 78),(R (R Z7541 u40 40) u104 104),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u93 Z1489 93),(R Z5172 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),(R (R Z5747 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3201,(R Z6806 u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3455,Z7062,(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),(R (R Z4543 u60 60) u124 124),(R Z7682 u88 88),(R u93 Z1070 93)⟩,⟨Z1756,(R Z5329 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2612 113),Z6062,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z334,Z3672,(R Z7236 u88 88),Z334⟩,⟨Z1211,(R Z4790 u84 84),(R (R Z7813 u40 40) u104 104),Z1211⟩,⟨(R u45 Z2095 45),(R (R Z5451 u60 60) u124 124),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2795,Z6382,Z2795,Z2795⟩⟩,⟨⟨Z557,Z3878,(R (R Z7370 u40 40) u104 104),Z557⟩,⟨Z1385,(R Z5090 u78 78),Z1385,Z1385⟩,⟨(R (R Z2291 u76 76) u124 124),Z5593,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2982,(R (R Z6624 u40 40) u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4234,(R Z7571 u88 88),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u29 Z1506 29),(R Z5192 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z5814 u60 60) u124 124),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3245,(R Z6824 u88 88),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3292,Z6864,(R u65 Z21 65)⟩,⟨(R Z930 u84 84),(R Z4297 u84 84),(R (R Z7609 u40 40) u104 104),(R Z930 u84 84)⟩,⟨(R u93 Z1580 93),Z5231,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z5859,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3531,(R (R Z7129 u40 40) u104 104),(R u1 Z200 1)⟩,⟨Z1138,(R (R Z4662 u60 60) u124 124),Z7714,Z1138⟩,⟨(R u100 Z1860 100),(R (R Z5365 u84 84) u103 103),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2705,Z6142,Z2705,Z2705⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3739,Z7274,(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1286 93),Z4825,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2175,(R (R Z5500 u60 60) u124 124),Z2175,Z2175⟩,⟨(R Z2839 u103 103),(R Z6458 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4018 u103 103),Z7494,(R u12 Z579 12)⟩,⟨Z1414,(R Z5116 u78 78),Z1414,Z1414⟩,⟨(R u109 Z2325 109),Z5658,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3043,Z6753,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3317,Z6969,(R u1 Z38 1)⟩,⟨(R Z984 u84 84),Z4356,(R Z7637 u88 88),(R Z984 u84 84)⟩,⟨Z1628,Z5280,Z1628,Z1628⟩,⟨(R u49 Z2530 49),(R (R Z5922 u40 40) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z267,Z3577,(R (R Z7180 u40 40) u104 104),Z267⟩,⟨Z1169,(R (R Z4711 u60 60) u124 124),Z7763,Z1169⟩,⟨Z1924,(R (R Z5396 u84 84) u103 103),Z1924,Z1924⟩,⟨Z2754,Z6222,Z2754,Z2754⟩⟩,⟨⟨Z459,Z3808,Z7314,Z459⟩,⟨Z1342,(R (R Z4891 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2204,(R (R Z5539 u60 60) u124 124),Z2204,Z2204⟩,⟨Z2871,Z6530,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z682 16),(R Z4138 u78 78),Z7513,(R u16 Z682 16)⟩,⟨(R u29 Z1468 29),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2358 109),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6777,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3352,(R (R Z7013 u40 40) u104 104),(R u65 Z71 65)⟩,⟨Z1002,(R (R Z4460 u60 60) u124 124),(R (R (R Z7665 u40 40) u88 88) u104 104),Z1002⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5310 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z5998 u40 40) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z309,Z3632,Z7221,Z309⟩,⟨(R Z1198 u88 88),(R Z4757 u78 78),(R (R Z7801 u40 40) u104 104),(R Z1198 u88 88)⟩,⟨(R Z1973 u104 104),(R (R (R Z5416 u60 60) u84 84) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2778,(R Z6356 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z512,Z3850,(R Z7342 u88 88),Z512⟩,⟨Z1364,(R (R Z5074 u78 78) u84 84),Z1364,Z1364⟩,⟨Z2239,(R (R Z5569 u60 60) u124 124),Z2239,Z2239⟩,⟨Z2946,Z6598,Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(R (R (R Z4180 u60 60) u78 78) u124 124),(R (R Z7545 u40 40) u104 104),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u93 Z1493 93),(R Z5177 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R (R Z5751 u60 60) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3208,Z6811,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,Z7082,(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),Z4595,(R (R Z7689 u40 40) u104 104),(R u93 Z1083 93)⟩,⟨Z1783,(R Z5335 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2616 113),Z6074,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3682,Z7242,(R Z348 u103 103)⟩,⟨Z1215,(R Z4794 u84 84),(R (R Z7817 u40 40) u104 104),Z1215⟩,⟨(R u109 Z2116 109),Z5460,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2803,(R Z6402 u88 88),Z2803,Z2803⟩⟩,⟨⟨(R Z561 u76 76),Z3882,(R (R Z7374 u40 40) u104 104),(R Z561 u76 76)⟩,⟨Z1391,(R Z5097 u78 78),Z1391,Z1391⟩,⟨(R u45 Z2301 45),Z5603,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2993 u124 124),Z6630,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4243 u60 60) u124 124),(R Z7575 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1510 29),(R Z5199 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z5824 u103 103),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3259,(R Z6828 u88 88),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3299,Z6877,(R u65 Z25 65)⟩,⟨Z934,(R (R (R Z4304 u60 60) u84 84) u124 124),Z7614,Z934⟩,⟨(R u93 Z1590 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),(R (R Z5863 u60 60) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3540,(R (R Z7145 u40 40) u104 104),(R u65 Z227 65)⟩,⟨(R Z1142 u88 88),Z4671,Z7720,(R Z1142 u88 88)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R (R Z5370 u60 60) u84 84) u124 124),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2719 113),Z6156,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z3762,Z7281,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1299 93),(R Z4851 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2182,(R (R Z5506 u60 60) u124 124),Z2182,Z2182⟩,⟨Z2845,(R Z6470 u88 88),Z2845,Z2845⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R (R Z4040 u60 60) u124 124),Z7498,(R u16 (R u12 Z583 12) 16)⟩,⟨(R u12 Z1419 12),(R Z5127 u78 78),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2330 45),(R (R Z5677 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3048 u124 124),Z6760,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,(R Z6977 u88 88),(R u1 Z43 1)⟩,⟨Z990,Z4366,(R Z7642 u88 88),Z990⟩,⟨(R Z1654 u88 88),(R Z5288 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2550 113),Z5958,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z283,Z3585,Z7186,Z283⟩,⟨Z1173,(R (R Z4722 u60 60) u124 124),(R (R Z7772 u40 40) u104 104),Z1173⟩,⟨Z1942,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1942,Z1942⟩,⟨Z2763,(R Z6246 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u12 Z471 12),Z3816,Z7323,(R u12 Z471 12)⟩,⟨Z1346,(R (R Z4901 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2212,Z5554,Z2212,Z2212⟩,⟨(R (R Z2889 u88 88) u104 104),Z6542,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z750,(R Z4148 u78 78),Z7519,Z750⟩,⟨(R u29 Z1475 29),(R Z5161 u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2381 u78 78),(R (R Z5735 u60 60) u124 124),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3176,(R (R Z6798 u40 40) u104 104),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3370,Z7028,(R u1 Z90 1)⟩,⟨Z1006,(R (R Z4504 u60 60) u124 124),(R Z7669 u88 88),Z1006⟩,⟨(R Z1736 u36 36),(R Z5318 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2588 49),Z6014,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z320,Z3639,(R Z7227 u88 88),Z320⟩,⟨Z1203,(R (R (R Z4765 u60 60) u78 78) u124 124),(R (R Z7805 u40 40) u104 104),Z1203⟩,⟨Z1989,Z5426,Z1989,Z1989⟩,⟨Z2782,Z6368,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z522 12),Z3861,Z7349,(R u12 Z522 12)⟩,⟨Z1374,(R (R Z5079 u78 78) u84 84),Z1374,Z1374⟩,⟨Z2243,Z5575,Z2243,Z2243⟩,⟨Z2965,(R (R Z6608 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z787 16),(R Z4190 u84 84),Z7550,(R u16 Z787 16)⟩,⟨(R u93 Z1497 93),(R Z5181 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),(R Z5795 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3228,Z6815,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3491,(R Z7095 u88 88),(R u65 Z128 65)⟩,⟨Z1098,(R (R Z4611 u60 60) u124 124),Z7698,Z1098⟩,⟨(R u100 Z1799 100),(R Z5339 u84 84),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2649 u36 36) u60 60),Z6090,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨(R Z352 u103 103),Z3688,(R (R Z7249 u40 40) u104 104),(R Z352 u103 103)⟩,⟨Z1219,(R Z4798 u84 84),Z7832,Z1219⟩,⟨Z2133,Z5474,Z2133,Z2133⟩,⟨Z2815,Z6414,Z2815,Z2815⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z3886,Z7379,(R u16 (R u12 Z566 12) 16)⟩,⟨Z1396,(R Z5101 u78 78),Z1396,Z1396⟩,⟨(R u109 Z2313 109),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2997,Z6680,Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4252,(R (R Z7580 u40 40) u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),(R Z5204 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2494 49),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3264,Z6833,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3273,(R (R Z6856 u40 40) u104 104),(R u1 Z6 1)⟩,⟨Z905,(R Z4260 u84 84),Z7596,Z905⟩,⟨(R u29 Z1555 29),Z5213,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R (R Z5840 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u12 Z152 12),Z3501,(R (R (R Z7110 u40 40) u88 88) u104 104),(R u12 Z152 12)⟩,⟨Z1114,(R (R (R Z4638 u60 60) u103 103) u124 124),(R (R Z7706 u40 40) u104 104),Z1114⟩,⟨(R u100 Z1847 100),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2654 u36 36) u60 60),Z6118,(R (R Z2654 u36 36) u60 60),(R (R Z2654 u36 36) u60 60)⟩⟩,⟨⟨Z359,Z3718,(R (R Z7266 u40 40) u104 104),Z359⟩,⟨Z1225,(R (R Z4810 u60 60) u124 124),Z1225,Z1225⟩,⟨Z2156,(R Z5483 u103 103),Z2156,Z2156⟩,⟨Z2828,Z6428,Z2828,Z2828⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R Z3985 u84 84),Z7391,(R u16 (R u12 Z572 12) 16)⟩,⟨Z1407,(R Z5108 u78 78),Z1407,Z1407⟩,⟨(R u109 Z2318 109),(R (R Z5644 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3018,Z6735,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3310,Z6916,(R u65 Z30 65)⟩,⟨Z959,Z4333,Z7621,Z959⟩,⟨(R u93 Z1595 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2522,Z5868,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3547,Z7159,Z247⟩,⟨(R Z1147 u88 88),(R (R Z4698 u60 60) u124 124),(R (R Z7741 u40 40) u104 104),(R Z1147 u88 88)⟩,⟨(R u45 Z1873 45),(R Z5388 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2737,Z6194,Z2737,Z2737⟩⟩,⟨⟨(R u65 Z434 65),Z3773,Z7290,(R u65 Z434 65)⟩,⟨Z1327,Z4872,Z1327,Z1327⟩,⟨Z2187,Z5525,Z2187,Z2187⟩,⟨Z2855,Z6498,Z2855,Z2855⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4124 u78 78),(R Z7505 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1435 u60 60),(R Z5136 u78 78),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2335 45),Z5701,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6768,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3331,Z6996,(R u65 Z64 65)⟩,⟨Z995,Z4406,(R Z7658 u88 88),Z995⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5299,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),Z5978,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3595,Z7209,(R Z294 u78 78)⟩,⟨Z1191,(R (R Z4728 u60 60) u124 124),Z7785,Z1191⟩,⟨Z1957,(R Z5408 u84 84),Z1957,Z1957⟩,⟨Z2771,Z6266,Z2771,Z2771⟩⟩,⟨⟨Z505,Z3826,(R Z7332 u88 88),Z505⟩,⟨Z1354,(R Z5062 u78 78),Z1354,Z1354⟩,⟨Z2224,(R Z5560 u103 103),Z2224,Z2224⟩,⟨(R u49 Z2895 49),Z6566,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4168 u78 78),Z7537,(R Z773 u80 80)⟩,⟨(R u93 Z1486 93),(R (R (R (R Z5169 u60 60) u78 78) u103 103) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),(R (R Z5744 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3195,Z6803,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3434,Z7059,(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),Z4536,(R Z7677 u88 88),(R u29 Z1044 29)⟩,⟨(R u100 Z1752 100),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2603 113),Z6050,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z329,Z3649,(R Z7233 u88 88),Z329⟩,⟨Z1208,(R Z4784 u84 84),(R (R Z7810 u40 40) u104 104),Z1208⟩,⟨Z2003,Z5442,Z2003,Z2003⟩,⟨Z2787,Z6374,Z2787,Z2787⟩⟩,⟨⟨Z554,Z3875,Z7364,Z554⟩,⟨Z1382,(R (R (R (R Z5085 u60 60) u78 78) u84 84) u124 124),Z1382,Z1382⟩,⟨(R u100 Z2270 100),(R (R Z5581 u60 60) u124 124),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R Z2972 u60 60),(R (R Z6618 u40 40) u104 104),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u16 Z792 16),Z4212,(R Z7567 u88 88),(R u16 Z792 16)⟩,⟨(R u29 Z1502 29),(R Z5189 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2467,Z5809,Z2467,Z2467⟩,⟨Z3235,(R (R (R Z6821 u40 40) u88 88) u104 104),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3280,(R (R Z6860 u40 40) u104 104),(R u1 Z18 1)⟩,⟨Z926,(R Z4292 u84 84),(R (R Z7606 u40 40) u104 104),Z926⟩,⟨(R u29 Z1567 29),Z5220,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2509 113),(R (R Z5851 u60 60) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3519,(R Z7117 u88 88),(R u100 Z180 100)⟩,⟨Z1127,Z4651,(R (R Z7710 u40 40) u104 104),Z1127⟩,⟨(R u100 Z1854 100),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2681,Z6134,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z367 16),Z3735,(R (R Z7270 u40 40) u104 104),(R u16 Z367 16)⟩,⟨(R u29 Z1255 29),Z4819,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2165,Z5495,Z2165,Z2165⟩,⟨(R Z2836 u103 103),Z6438,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z3994,(R Z7489 u88 88),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1411,(R (R (R Z5112 u60 60) u78 78) u124 124),Z1411,Z1411⟩,⟨(R u109 Z2322 109),(R (R Z5651 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3037,Z6746,Z3037,Z3037⟩⟩⟩,⟨⟨⟨Z35,Z3314,Z6952,Z35⟩,⟨Z980,Z4350,Z7632,Z980⟩,⟨Z1624,Z5264,Z1624,Z1624⟩,⟨(R u49 Z2526 49),(R (R Z5872 u60 60) u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z262,Z3572,Z7172,Z262⟩,⟨Z1155,Z4704,(R (R Z7746 u40 40) u104 104),Z1155⟩,⟨(R u109 Z1906 109),(R (R Z5393 u84 84) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2748,Z6206,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z447 65),Z3797,Z7311,(R u65 Z447 65)⟩,⟨Z1335,(R (R (R Z4880 u60 60) u103 103) u124 124),Z1335,Z1335⟩,⟨Z2198,(R Z5534 u103 103),Z2198,Z2198⟩,⟨(R Z2864 u40 40),Z6512,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4132 u78 78),(R Z7509 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5142 u78 78),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2339 45),(R (R Z5722 u60 60) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6774,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3339,(R (R Z7009 u40 40) u104 104),(R u65 Z68 65)⟩,⟨Z999,Z4450,(R (R (R Z7662 u40 40) u88 88) u104 104),Z999⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5307 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,Z5986,Z2575,Z2575⟩⟩,⟨⟨(R Z299 u78 78),Z3615,Z7213,(R Z299 u78 78)⟩,⟨(R Z1195 u88 88),(R Z4753 u78 78),(R (R Z7798 u40 40) u104 104),(R Z1195 u88 88)⟩,⟨Z1969,(R Z5413 u84 84),Z1969,Z1969⟩,⟨Z2775,Z6350,Z2775,Z2775⟩⟩,⟨⟨(R Z509 u76 76),Z3843,(R Z7339 u88 88),(R Z509 u76 76)⟩,⟨Z1358,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1358,Z1358⟩,⟨Z2236,(R Z5564 u103 103),Z2236,Z2236⟩,⟨(R u113 Z2933 113),Z6582,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z779 16),(R Z4176 u78 78),(R (R Z7542 u40 40) u104 104),(R u16 Z779 16)⟩,⟨(R u93 Z1490 93),(R Z5173 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2396 45),Z5748,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3205,Z6807,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3456,Z7064,(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),(R (R Z4544 u60 60) u124 124),(R Z7683 u88 88),(R u93 Z1076 93)⟩,⟨Z1763,(R (R Z5332 u84 84) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2613 113),Z6066,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z340,Z3675,(R Z7237 u88 88),Z340⟩,⟨Z1212,(R (R Z4791 u84 84) u103 103),(R (R Z7814 u40 40) u104 104),Z1212⟩,⟨(R u45 Z2096 45),Z5455,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2796,Z6386,Z2796,Z2796⟩⟩,⟨⟨Z558,Z3879,(R (R Z7371 u40 40) u104 104),Z558⟩,⟨Z1388,(R Z5091 u78 78),Z1388,Z1388⟩,⟨(R u45 Z2297 45),(R (R Z5595 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2989,(R (R Z6625 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4236,(R Z7572 u88 88),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u29 Z1507 29),(R Z5193 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2484 u80 80),(R (R Z5815 u60 60) u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3246,(R Z6825 u88 88),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3293,Z6865,(R u65 Z22 65)⟩,⟨(R Z931 u84 84),(R Z4298 u84 84),(R (R Z7610 u40 40) u104 104),(R Z931 u84 84)⟩,⟨(R u93 Z1581 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),(R (R Z5860 u60 60) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z218,Z3533,(R (R Z7137 u40 40) u104 104),Z218⟩,⟨Z1139,(R (R Z4664 u60 60) u124 124),Z7715,Z1139⟩,⟨(R u100 Z1864 100),(R Z5367 u84 84),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2708 113),Z6146,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3756,Z7275,(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1287 93),Z4831,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2176,Z5501,Z2176,Z2176⟩,⟨Z2840,(R (R (R Z6462 u40 40) u88 88) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z580 12),Z4036,Z7495,(R u12 Z580 12)⟩,⟨Z1415,(R Z5122 u78 78),Z1415,Z1415⟩,⟨(R u109 Z2326 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3044,(R (R Z6756 u40 40) u104 104),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,(R Z6971 u88 88),(R u1 Z39 1)⟩,⟨(R Z985 u84 84),(R (R Z4358 u60 60) u124 124),(R Z7638 u88 88),(R Z985 u84 84)⟩,⟨Z1639,Z5281,Z1639,Z1639⟩,⟨(R u49 Z2531 49),(R (R Z5923 u40 40) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z270,Z3578,Z7181,Z270⟩,⟨Z1170,(R (R Z4712 u60 60) u124 124),(R (R Z7769 u40 40) u104 104),Z1170⟩,⟨Z1930,(R Z5397 u84 84),Z1930,Z1930⟩,⟨Z2756,Z6224,Z2756,Z2756⟩⟩,⟨⟨(R u12 Z460 12),Z3810,Z7316,(R u12 Z460 12)⟩,⟨Z1343,(R (R Z4895 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2207,Z5541,Z2207,Z2207⟩,⟨Z2877,Z6534,Z2877,Z2877⟩⟩,⟨⟨Z696,(R Z4140 u78 78),(R (R Z7514 u40 40) u104 104),Z696⟩,⟨(R u29 Z1470 29),(R Z5146 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2360 109),(R Z5731 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3158,Z6793,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z87,Z3353,(R (R Z7015 u40 40) u104 104),Z87⟩,⟨Z1003,Z4462,(R (R (R Z7666 u40 40) u88 88) u104 104),Z1003⟩,⟨Z1712,(R (R Z5311 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2579 49),(R (R Z6000 u40 40) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z310,Z3633,Z7223,Z310⟩,⟨(R Z1199 u88 88),(R (R Z4760 u78 78) u103 103),(R (R Z7802 u40 40) u104 104),(R Z1199 u88 88)⟩,⟨(R Z1974 u104 104),(R Z5417 u84 84),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2779,Z6358,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z516 12),Z3854,Z7344,(R u12 Z516 12)⟩,⟨Z1367,(R (R Z5075 u78 78) u84 84),Z1367,Z1367⟩,⟨Z2240,Z5571,Z2240,Z2240⟩,⟨Z2952,(R (R Z6602 u40 40) u104 104),Z2952,Z2952⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(R Z4182 u78 78),Z7546,(R u16 (R u12 Z783 12) 16)⟩,⟨(R u93 Z1494 93),(R Z5178 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),Z5752,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3209,Z6812,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3471,(R Z7083 u88 88),(R u65 Z125 65)⟩,⟨(R u93 Z1088 93),Z4596,Z7690,(R u93 Z1088 93)⟩,⟨(R Z1787 u36 36),(R Z5336 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2617 113),Z6078,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3683,Z7243,(R Z349 u103 103)⟩,⟨Z1216,(R Z4795 u84 84),Z7821,Z1216⟩,⟨(R u109 Z2121 109),(R (R Z5461 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2804,(R Z6404 u88 88),Z2804,Z2804⟩⟩,⟨⟨(R Z562 u76 76),Z3883,(R (R Z7375 u40 40) u104 104),(R Z562 u76 76)⟩,⟨Z1392,(R Z5098 u78 78),Z1392,Z1392⟩,⟨(R u45 Z2305 45),(R (R Z5605 u60 60) u124 124),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z2994 u124 124),Z6638,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4244 u60 60) u124 124),(R Z7576 u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1527 93),(R (R Z5200 u84 84) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3260,Z6830,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3300,Z6879,(R u65 Z26 65)⟩,⟨Z936,(R Z4306 u84 84),Z7616,Z936⟩,⟨(R u93 Z1591 93),Z5245,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2517 113),Z5864,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3542,(R (R Z7147 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R Z1143 u88 88),(R (R Z4682 u60 60) u124 124),Z7726,(R Z1143 u88 88)⟩,⟨(R u100 Z1868 100),(R Z5371 u84 84),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2720 113),Z6170,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3763,Z7284,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1304,Z4852,Z1304,Z1304⟩,⟨Z2183,(R (R Z5507 u60 60) u124 124),Z2183,Z2183⟩,⟨Z2847,(R Z6472 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z4042,Z7499,(R u16 (R u12 Z584 12) 16)⟩,⟨(R u12 Z1421 12),(R Z5131 u78 78),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2331 45),(R (R Z5690 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3049 u124 124),Z6761,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,(R Z6979 u88 88),(R u1 Z44 1)⟩,⟨Z991,Z4378,(R (R (R Z7644 u40 40) u88 88) u104 104),Z991⟩,⟨(R Z1655 u80 80),(R (R (R Z5289 u60 60) u103 103) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2551 113),Z5962,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z285,Z3589,Z7202,Z285⟩,⟨Z1174,(R (R Z4723 u60 60) u124 124),(R (R Z7773 u40 40) u104 104),Z1174⟩,⟨Z1943,(R Z5401 u84 84),Z1943,Z1943⟩,⟨Z2764,Z6254,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z472 12),Z3817,(R (R Z7324 u40 40) u104 104),(R u12 Z472 12)⟩,⟨Z1347,(R (R Z4902 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2213,(R (R Z5556 u60 60) u124 124),Z2213,Z2213⟩,⟨(R (R Z2890 u88 88) u104 104),Z6546,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z767,(R Z4155 u78 78),(R (R Z7523 u40 40) u104 104),Z767⟩,⟨(R u29 Z1477 29),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2382,Z5738,Z2382,Z2382⟩,⟨Z3180,Z6799,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3375,Z7030,(R u1 Z91 1)⟩,⟨Z1007,(R Z4522 u103 103),(R Z7671 u88 88),Z1007⟩,⟨Z1737,(R Z5320 u84 84),Z1737,Z1737⟩,⟨(R u49 Z2589 49),Z6030,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z321,Z3641,(R Z7229 u88 88),Z321⟩,⟨Z1204,(R Z4768 u84 84),(R (R Z7806 u40 40) u104 104),Z1204⟩,⟨Z1994,(R (R Z5428 u60 60) u124 124),Z1994,Z1994⟩,⟨Z2783,(R (R Z6369 u40 40) u104 104),Z2783,Z2783⟩⟩,⟨⟨Z524,Z3866,Z7350,Z524⟩,⟨Z1375,(R (R Z5081 u78 78) u84 84),Z1375,Z1375⟩,⟨(R u12 Z2246 12),Z5576,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2967 u60 60),(R (R Z6610 u40 40) u104 104),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R Z4192 u84 84),Z7552,(R u16 (R u12 Z788 12) 16)⟩,⟨(R u93 Z1498 93),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2424 109),(R (R Z5799 u60 60) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3229,Z6816,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3495,(R (R Z7099 u40 40) u104 104),(R u65 Z129 65)⟩,⟨Z1107,(R (R Z4612 u60 60) u124 124),Z7699,Z1107⟩,⟨(R u100 Z1800 100),(R Z5340 u84 84),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2650 u60 60),Z6094,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z353,Z3707,Z7252,Z353⟩,⟨Z1220,Z4799,Z7838,Z1220⟩,⟨Z2136,Z5475,Z2136,Z2136⟩,⟨Z2817,(R (R Z6418 u40 40) u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u12 Z567 12),Z3892,Z7381,(R u12 Z567 12)⟩,⟨Z1400,(R Z5102 u78 78),Z1400,Z1400⟩,⟨(R u109 Z2314 109),(R Z5630 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2998 u124 124),Z6698,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4253 u84 84),Z7582,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2496 49),(R Z5831 u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3266,Z6834,Z3266,Z3266⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3274,(R (R Z6857 u40 40) u104 104),(R u1 Z7 1)⟩,⟨Z906,(R Z4277 u84 84),(R (R Z7597 u40 40) u104 104),Z906⟩,⟨(R u29 Z1557 29),Z5217,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2506 113),(R (R Z5844 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u12 Z158 12),Z3503,(R Z7111 u88 88),(R u12 Z158 12)⟩,⟨Z1116,(R (R (R Z4639 u60 60) u103 103) u124 124),(R (R Z7707 u40 40) u104 104),Z1116⟩,⟨(R u100 Z1848 100),(R Z5357 u84 84),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2660 100),(R Z6122 u88 88),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R u16 Z361 16),Z3719,(R (R Z7267 u40 40) u104 104),(R u16 Z361 16)⟩,⟨Z1226,Z4811,Z1226,Z1226⟩,⟨Z2158,(R (R (R Z5485 u60 60) u103 103) u124 124),Z2158,Z2158⟩,⟨Z2831,Z6430,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z573 12),(R Z3988 u84 84),Z7393,(R u12 Z573 12)⟩,⟨Z1408,(R Z5109 u78 78),Z1408,Z1408⟩,⟨(R u109 Z2319 109),Z5646,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3021 u60 60),(R Z6736 u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3311 u124 124),Z6948,(R u65 Z31 65)⟩,⟨Z960,Z4334,Z7622,Z960⟩,⟨Z1606,Z5259,Z1606,Z1606⟩,⟨(R u49 Z2523 49),(R (R Z5869 u60 60) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z255,Z3550,Z7161,Z255⟩,⟨Z1148,(R (R Z4699 u60 60) u124 124),(R (R Z7742 u40 40) u104 104),Z1148⟩,⟨(R u45 Z1885 45),(R Z5389 u84 84),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2742,Z6198,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z440 65),Z3793,Z7291,(R u65 Z440 65)⟩,⟨Z1328,(R (R Z4873 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2188,Z5527,Z2188,Z2188⟩,⟨Z2858,(R (R Z6502 u40 40) u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4126 u78 78) u84 84),(R Z7506 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1440,(R Z5139 u78 78),Z1440,Z1440⟩,⟨(R u45 Z2336 45),(R (R Z5702 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6770,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3333,Z6998,(R u65 Z65 65)⟩,⟨Z996,(R (R Z4410 u60 60) u124 124),(R Z7659 u88 88),Z996⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5300 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),Z5980,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3596,Z7210,(R Z295 u78 78)⟩,⟨Z1192,Z4731,Z7791,Z1192⟩,⟨Z1960,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1960,Z1960⟩,⟨Z2772,Z6270,Z2772,Z2772⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3827,(R Z7334 u88 88),(R (R Z506 u76 76) u78 78)⟩,⟨Z1355,(R Z5064 u78 78),Z1355,Z1355⟩,⟨Z2225,(R Z5561 u103 103),Z2225,Z2225⟩,⟨(R u113 Z2921 113),(R (R Z6570 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4170 u78 78),(R (R Z7539 u40 40) u104 104),(R Z774 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z5170 u78 78) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2393 45),Z5745,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3198,Z6804,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3451,(R (R Z7060 u40 40) u104 104),(R u1 Z102 1)⟩,⟨(R u29 Z1056 29),Z4538,(R Z7678 u88 88),(R u29 Z1056 29)⟩,⟨(R u100 Z1753 100),(R Z5325 u84 84),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2604 113),(R Z6054 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z331,Z3651,(R Z7234 u88 88),Z331⟩,⟨Z1209,(R Z4785 u84 84),(R (R Z7811 u40 40) u104 104),Z1209⟩,⟨(R u45 Z2084 45),Z5443,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2790,Z6378,Z2790,Z2790⟩⟩,⟨⟨Z555,Z3876,Z7365,Z555⟩,⟨Z1383,(R (R Z5086 u78 78) u84 84),Z1383,Z1383⟩,⟨(R u100 Z2273 100),(R (R Z5584 u60 60) u124 124),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z2978,(R (R Z6620 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u16 Z793 16),(R Z4224 u103 103),(R Z7568 u88 88),(R u16 Z793 16)⟩,⟨(R u29 Z1504 29),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2473,Z5810,Z2473,Z2473⟩,⟨Z3237,(R Z6822 u88 88),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3284,(R (R Z6861 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z927,(R Z4294 u84 84),(R (R Z7607 u40 40) u104 104),Z927⟩,⟨(R u29 Z1568 29),Z5224,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),(R (R Z5854 u60 60) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3527,(R (R Z7120 u40 40) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1128,Z4656,(R (R Z7711 u40 40) u104 104),Z1128⟩,⟨(R u100 Z1858 100),(R Z5361 u84 84),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2682 49),(R (R Z6138 u40 40) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3737,(R (R Z7271 u40 40) u104 104),(R u16 Z370 16)⟩,⟨(R u29 Z1260 29),Z4822,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2166,(R (R Z5496 u60 60) u124 124),Z2166,Z2166⟩,⟨(R Z2837 u103 103),(R Z6450 u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4006,Z7490,(R u16 (R u12 Z577 12) 16)⟩,⟨Z1412,(R Z5113 u78 78),Z1412,Z1412⟩,⟨(R u109 Z2323 109),Z5652,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3038,Z6748,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3315 u124 124),Z6956,(R u1 Z36 1)⟩,⟨Z981,Z4352,(R Z7634 u88 88),Z981⟩,⟨(R u16 Z1625 16),(R (R Z5265 u60 60) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2528 49),Z5883,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z263,Z3574,(R Z7176 u88 88),Z263⟩,⟨Z1158,(R (R Z4709 u60 60) u124 124),(R (R Z7747 u40 40) u104 104),Z1158⟩,⟨(R u109 Z1917 109),(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2749,Z6210,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z452 65),Z3799,(R (R Z7312 u40 40) u104 104),(R u65 Z452 65)⟩,⟨Z1336,(R Z4882 u103 103),Z1336,Z1336⟩,⟨Z2199,Z5537,Z2199,Z2199⟩,⟨Z2867,Z6518,Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4134 u78 78),(R Z7510 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5143 u78 78),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2356 109),(R Z5727 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6775,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3341,(R (R Z7010 u40 40) u104 104),(R u65 Z69 65)⟩,⟨Z1000,Z4454,(R (R (R Z7663 u40 40) u88 88) u104 104),Z1000⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5308,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),Z5988,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,Z3619,(R Z7215 u88 88),Z300⟩,⟨(R Z1196 u88 88),(R Z4754 u78 78),(R (R Z7799 u40 40) u104 104),(R Z1196 u88 88)⟩,⟨(R Z1971 u104 104),(R Z5414 u84 84),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2776,Z6352,Z2776,Z2776⟩⟩,⟨⟨(R Z510 u78 78),Z3847,(R Z7340 u88 88),(R Z510 u78 78)⟩,⟨Z1359,(R Z5071 u78 78),Z1359,Z1359⟩,⟨Z2237,Z5566,Z2237,Z2237⟩,⟨(R u113 Z2934 113),Z6586,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z780 16),(R (R (R Z4178 u60 60) u78 78) u124 124),(R (R Z7543 u40 40) u104 104),(R u16 Z780 16)⟩,⟨(R u93 Z1491 93),(R Z5174 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2397 45),Z5749,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3206,Z6809,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3458,Z7065,(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),Z4550,(R Z7684 u88 88),(R u93 Z1077 93)⟩,⟨Z1765,(R Z5333 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R (R Z6070 u40 40) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z343,Z3677,(R (R Z7240 u40 40) u104 104),Z343⟩,⟨Z1213,(R Z4792 u84 84),(R (R Z7815 u40 40) u104 104),Z1213⟩,⟨(R u109 Z2110 109),(R Z5456 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2797,Z6388,Z2797,Z2797⟩⟩,⟨⟨(R Z559 u76 76),Z3880,(R (R Z7372 u40 40) u104 104),(R Z559 u76 76)⟩,⟨Z1389,(R Z5093 u78 78),Z1389,Z1389⟩,⟨(R u45 Z2298 45),Z5601,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2990,(R (R Z6627 u40 40) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z801 16),Z4240,(R Z7573 u88 88),(R u16 Z801 16)⟩,⟨(R u29 Z1508 29),(R Z5194 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z5820 u60 60) u103 103) u124 124),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3255,(R Z6826 u88 88),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3294,Z6867,(R u65 Z23 65)⟩,⟨(R Z932 u84 84),(R Z4300 u84 84),(R (R Z7611 u40 40) u104 104),(R Z932 u84 84)⟩,⟨(R u93 Z1582 93),Z5234,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3536,Z7138,(R u65 Z221 65)⟩,⟨Z1140,Z4667,Z7716,Z1140⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5368 u84 84),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u113 Z2713 113),Z6150,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3758,Z7278,(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1292 93),(R (R Z4835 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2177,Z5502,Z2177,Z2177⟩,⟨Z2841,(R (R (R Z6464 u40 40) u88 88) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4038 u60 60) u124 124),Z7496,(R u12 Z581 12)⟩,⟨(R u12 Z1416 12),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2328 109),Z5674,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3046 u124 124),Z6757,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3319,(R (R (R Z6974 u40 40) u88 88) u104 104),(R u1 Z41 1)⟩,⟨(R Z986 u84 84),(R (R Z4360 u60 60) u124 124),(R Z7640 u88 88),(R Z986 u84 84)⟩,⟨Z1645,(R (R Z5282 u60 60) u124 124),Z1645,Z1645⟩,⟨(R u49 Z2532 49),Z5939,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z276,Z3579,Z7183,Z276⟩,⟨Z1171,Z4714,(R (R Z7770 u40 40) u104 104),Z1171⟩,⟨Z1931,(R Z5398 u84 84),Z1931,Z1931⟩,⟨Z2757,Z6238,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z462 12),Z3811,Z7318,(R u12 Z462 12)⟩,⟨Z1344,(R (R Z4898 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2209,(R Z5551 u103 103),Z2209,Z2209⟩,⟨(R Z2887 u104 104),(R (R Z6538 u40 40) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z724,(R Z4144 u78 78),Z7516,Z724⟩,⟨(R u29 Z1473 29),(R Z5147 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2361 109),Z5733,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3169,(R Z6794 u88 88),Z3169,Z3169⟩⟩⟩,⟨⟨⟨Z88,Z3357,Z7017,Z88⟩,⟨Z1004,Z4470,(R Z7667 u88 88),Z1004⟩,⟨(R Z1733 u36 36),(R Z5313 u84 84),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2586 49),Z6006,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z316,Z3635,Z7224,Z316⟩,⟨Z1200,(R Z4761 u78 78),(R (R Z7803 u40 40) u104 104),Z1200⟩,⟨Z1975,Z5420,Z1975,Z1975⟩,⟨Z2780,Z6362,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z518 12),Z3855,(R (R Z7345 u40 40) u104 104),(R u12 Z518 12)⟩,⟨Z1368,(R (R Z5076 u78 78) u84 84),Z1368,Z1368⟩,⟨Z2241,Z5573,Z2241,Z2241⟩,⟨Z2953,(R (R Z6604 u40 40) u104 104),Z2953,Z2953⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R Z4184 u78 78),Z7547,(R u16 (R u12 Z784 12) 16)⟩,⟨(R u93 Z1495 93),(R Z5179 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),(R Z5791 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3211,Z6813,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,(R (R Z7087 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1091,Z4604,Z7696,Z1091⟩,⟨(R Z1788 u36 36),(R (R (R Z5337 u60 60) u84 84) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2626,Z6082,Z2626,Z2626⟩⟩,⟨⟨(R Z350 u103 103),Z3684,Z7245,(R Z350 u103 103)⟩,⟨Z1217,(R (R (R Z4796 u60 60) u84 84) u124 124),Z7828,Z1217⟩,⟨(R u109 Z2122 109),Z5463,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2807,Z6406,Z2807,Z2807⟩⟩,⟨⟨(R Z563 u76 76),Z3884,(R (R Z7376 u40 40) u104 104),(R Z563 u76 76)⟩,⟨Z1394,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1394,Z1394⟩,⟨(R u45 Z2306 45),(R (R Z5622 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2995 u124 124),Z6658,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4246,(R Z7577 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1528 93),(R Z5202 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2492 49),(R Z5827 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3261,(R (R Z6831 u40 40) u104 104),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3304,(R (R Z6893 u40 40) u104 104),(R u65 Z27 65)⟩,⟨Z941,(R Z4308 u84 84),Z7618,Z941⟩,⟨(R u93 Z1592 93),Z5247,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2518 113),Z5865,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3543,(R (R Z7148 u40 40) u104 104),(R u65 Z233 65)⟩,⟨(R Z1144 u88 88),(R (R Z4683 u60 60) u124 124),Z7728,(R Z1144 u88 88)⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5383 u84 84),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u113 Z2726 113),Z6178,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z406,Z3765,Z7286,Z406⟩,⟨Z1307,Z4854,Z1307,Z1307⟩,⟨Z2184,Z5516,Z2184,Z2184⟩,⟨Z2849,(R Z6478 u88 88),Z2849,Z2849⟩⟩,⟨⟨(R u12 Z585 12),Z4044,Z7500,(R u12 Z585 12)⟩,⟨(R u12 Z1425 12),(R Z5132 u78 78),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2332 45),Z5694,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3050 u124 124),Z6762,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3326,(R Z6981 u88 88),(R u1 Z45 1)⟩,⟨Z992,(R Z4392 u103 103),(R Z7651 u88 88),Z992⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5291 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z5966,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z286,Z3591,(R Z7203 u88 88),Z286⟩,⟨Z1186,(R (R Z4724 u60 60) u124 124),(R (R Z7774 u40 40) u104 104),Z1186⟩,⟨(R Z1948 u40 40),(R Z5403 u84 84),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2768,Z6258,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z475 12),Z3823,Z7325,(R u12 Z475 12)⟩,⟨Z1348,(R (R Z5057 u78 78) u84 84),Z1348,Z1348⟩,⟨Z2219,Z5557,Z2219,Z2219⟩,⟨(R (R Z2891 u88 88) u104 104),Z6550,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z769,(R Z4156 u78 78),Z7526,Z769⟩,⟨(R u29 Z1483 29),(R Z5163 u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2383 45),(R (R Z5740 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3181,Z6800,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3382,Z7050,(R u1 Z92 1)⟩,⟨Z1008,(R Z4524 u103 103),(R Z7672 u88 88),Z1008⟩,⟨(R u100 Z1749 100),(R Z5321 u84 84),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2590 49),Z6034,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z323,Z3642,(R (R (R Z7230 u40 40) u88 88) u104 104),Z323⟩,⟨Z1205,Z4772,(R (R Z7807 u40 40) u104 104),Z1205⟩,⟨Z1996,(R Z5435 u103 103),Z1996,Z1996⟩,⟨Z2784,(R (R Z6370 u40 40) u104 104),Z2784,Z2784⟩⟩,⟨⟨Z531,Z3868,Z7351,Z531⟩,⟨Z1377,(R (R Z5082 u78 78) u84 84),Z1377,Z1377⟩,⟨(R u12 Z2249 12),Z5577,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2968 u60 60),(R (R Z6612 u40 40) u104 104),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4194,Z7554,(R u16 (R u12 Z789 12) 16)⟩,⟨(R u93 Z1499 93),(R Z5186 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,(R (R Z5804 u60 60) u124 124),Z2435,Z2435⟩,⟨Z3232,Z6817,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3496,Z7101,(R u65 Z130 65)⟩,⟨Z1108,Z4616,Z7702,Z1108⟩,⟨(R u100 Z1801 100),(R Z5345 u84 84),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R Z2651 u36 36),Z6102,(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z354,Z3708,Z7255,Z354⟩,⟨Z1221,Z4802,Z7843,Z1221⟩,⟨Z2150,Z5476,Z2150,Z2150⟩,⟨Z2818,(R (R Z6420 u40 40) u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u12 Z569 12),(R Z3978 u78 78),Z7383,(R u12 Z569 12)⟩,⟨Z1402,(R Z5103 u78 78),Z1402,Z1402⟩,⟨(R u109 Z2315 109),Z5633,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2999,Z6720,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4254 u84 84),Z7583,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5206 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2497 49),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3267,Z6837,Z3267,Z3267⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36911 ok36911)
