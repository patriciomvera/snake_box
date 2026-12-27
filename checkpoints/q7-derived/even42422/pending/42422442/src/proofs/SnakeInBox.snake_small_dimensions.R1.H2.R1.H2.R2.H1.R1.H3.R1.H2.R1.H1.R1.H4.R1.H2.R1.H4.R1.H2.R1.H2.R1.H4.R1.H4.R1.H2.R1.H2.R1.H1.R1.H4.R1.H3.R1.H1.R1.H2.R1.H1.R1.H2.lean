import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s23095 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 85772107743256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 13422805064) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8560226109437932765320) (lf 127557308317776) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 2007273)) (node (node (lf 1155085) (lf 98966515908636) (lf 1155085) (lf 1155085)) (node (lf 91277957880799342247591950) (lf 137998776008726) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 1531287650685304900) (lf 3342661)) (node (node (lf 79724123619464) (lf 10604232734) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407757334) (lf 1130534361642156102) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1826911) (lf 10201096216)) (node (node (lf 13745439023113) (lf 11677728814) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187619047702576) (lf 972868788506902542) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15638241481) (lf 7526956208386795044880))) (node (node (node (lf 4630683653) (lf 98966247473176) (lf 4630683653) (lf 4630683653)) (node (lf 3288653833) (lf 16845438984) (lf 3288653833) (lf 3288653833)) (node (lf 130306155323589) (lf 8560036937906308562980) (lf 130306155323589) (lf 130306155323589)) (lf 14093884496544365527102)) (node (node (lf 112710479126669) (lf 109961632350236) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719377) (lf 2056408) (lf 3288719377) (lf 3288719377)) (lf 1761367) (lf 3424599)) (node (node (lf 46731190542357) (lf 918828887084285996) (lf 46731190542357) (lf 46731190542357)) (node (lf 1007677) (lf 76974940848136) (lf 1007677) (lf 1007677)) (lf 942183) (lf 94568939257900)) (node (node (lf 828746454143238280) (lf 7822320306140008218676) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926681079912863791333380) (lf 14496743446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906480301) (lf 7526983229984559317008))) (node (node (node (lf 10134560903) (lf 963853891597418520) (lf 10134560903) (lf 10134560903)) (node (lf 10920940896786848186376) (lf 1130494775330652172) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 7449665551) (lf 118758396264486) (lf 7449665551) (lf 7449665551)) (lf 3424537)) (node (node (lf 3154370575) (lf 7527046288075924013086) (lf 3154370575) (lf 3154370575)) (node (lf 64325255864341) (lf 138003206160422) (lf 64325255864341) (lf 64325255864341)) (lf 9076798002144061472918) (lf 3195235)) (node (node (lf 117110136316053) (lf 954857687458938924) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466539) (lf 738665108900970504) (lf 1466539) (lf 1466539)) (lf 15638241477) (lf 112163272884288)) (node (node (lf 1279055281468424204) (lf 524342) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 118210990497927) (lf 114360350015526) (lf 118210990497927) (lf 118210990497927)) (lf 130857723298000) (lf 810727101388193808))) (node (node (node (lf 110510650499207) (lf 94568469331996) (lf 110510650499207) (lf 110510650499207)) (node (lf 130304812884133) (lf 1130533258372415502) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027432081) (lf 129756868476976) (lf 14027432081) (lf 14027432081)) (lf 3424567)) (node (node (lf 44531361898509) (lf 86867861487646) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322458773) (lf 1130512370469748792) (lf 134702322458773) (lf 134702322458773)) (lf 12765696389844098957338) (lf 3219847)) (node (node (lf 47832447000599) (lf 954858784151830574) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564735) (lf 9395634188) (lf 1564735) (lf 1564735)) (lf 16577798375) (lf 14362894422)) (node (node (lf 999903581552459918) (lf 109959619084352) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729796874249) (lf 127555697705016) (lf 57729796874249) (lf 57729796874249)) (lf 1103514964915290292) (lf 79173293441040)))) (node (node (node (node (lf 1335429) (lf 86871619387416) (lf 1335429) (lf 1335429)) (node (lf 3691372583) (lf 13690994764) (lf 3691372583) (lf 3691372583)) (node (lf 630859) (lf 15571026024) (lf 630859) (lf 630859)) (lf 16443580601)) (node (node (lf 42334217805837) (lf 918820090991263772) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384971407) (lf 1130531059885998102) (lf 131403384971407) (lf 131403384971407)) (lf 117112149942421) (lf 3440973)) (node (node (lf 114358941237384) (lf 7822203208151649861676) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339772813337) (lf 1130531063778312272) (lf 31339772813337) (lf 31339772813337)) (lf 6510338079) (lf 10940022812)) (node (node (lf 1261038683667218440) (lf 954862082686631988) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 565315) (lf 9932505108) (lf 565315) (lf 565315)) (lf 16040960235) (lf 5829873768000938803216))) (node (node (node (lf 13221568645) (lf 10200989720) (lf 13221568645) (lf 13221568645)) (node (lf 7046750217) (lf 1130504670667014152) (lf 7046750217) (lf 7046750217)) (node (lf 8707854109071898132676) (lf 118758262046756) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3293443)) (node (node (lf 112711552835717) (lf 918820094346887196) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605713) (lf 16846274670) (lf 35737416605713) (lf 35737416605713)) (lf 12618104422856248672326) (lf 3473755)) (node (node (lf 83418980840614172431630340) (lf 918828887084367916) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1007679) (lf 81372987424776) (lf 1007679) (lf 1007679)) (lf 1990885) (lf 11544059948)) (node (node (lf 972878684850667656) (lf 112162266251316) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 117111478853765) (lf 972891878788300822) (lf 117111478853765) (lf 117111478853765)) (lf 8523735087) (lf 6641602564839673528336))) (node (node (node (lf 11208351879) (lf 6641539521041959993372) (lf 11208351879) (lf 11208351879)) (node (lf 11611234443) (lf 1130533258238197772) (lf 11611234443) (lf 11611234443)) (node (lf 1712209) (lf 8560118003799113007142) (lf 1712209) (lf 1712209)) (lf 3359007)) (node (node (lf 96216999387271) (lf 783713200205316126) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025198314593337364) (lf 1130537658029604902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 119311441764505) (lf 3211625)) (node (node (lf 117110136283269) (lf 810743594733699118) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056347) (lf 118756382998536) (lf 2056347) (lf 2056347)) (lf 15906676901) (lf 548928)) (node (node (lf 990895282651873428) (lf 13690830902) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1035937878814244998) (lf 12348489776) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16443662515) (lf 810727106220032016))) (node (node (node (lf 110511187370117) (lf 7379481341585722294300) (lf 110511187370117) (lf 110511187370117)) (node (lf 1062944631225090188) (lf 1130493676355878932) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 972891881070002232) (lf 5839167571) (lf 5839167571)) (lf 3350935)) (node (node (lf 26939175837705) (lf 954849988058808350) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002839869819446395028) (lf 1130534360702631992) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 2056413) (lf 3408255)) (node (node (lf 118207768879251) (lf 95665967857710) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523358271) (lf 118756651433996) (lf 8523358271) (lf 8523358271)) (lf 16040911047) (lf 1597536)) (node (node (lf 417827) (lf 112158642372672) (lf 417827) (lf 417827)) (node (lf 119310502125705) (lf 14497120324) (lf 119310502125705) (lf 119310502125705)) (lf 13798732086116386390102) (lf 112159850332176)))) (node (node (node (node (lf 1335431) (lf 94568200896536) (lf 1335431) (lf 1335431)) (node (lf 126455515504802) (lf 14227865684) (lf 126455515504802) (lf 126455515504802)) (node (lf 1679437) (lf 130857453863016) (lf 1679437) (lf 1679437)) (lf 1777849)) (node (node (lf 112709673787531) (lf 85770363125788) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071952929991475342) (lf 16845684774) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 121510330671253) (lf 3457359)) (node (node (lf 12013707411) (lf 810742495222071340) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542169) (lf 1130538760359821392) (lf 35737953542169) (lf 35737953542169)) (lf 778271) (lf 107212987432990)) (node (node (lf 119307280507029) (lf 900818886352961588) (lf 119307280507029) (lf 119307280507029)) (node (lf 1614019) (lf 14496727060) (lf 1614019) (lf 1614019)) (lf 1941613) (lf 702640711002193936))) (node (node (node (lf 11074183301) (lf 83571339952152) (lf 11074183301) (lf 11074183301)) (node (lf 3825508361) (lf 138003205914632) (lf 3825508361) (lf 3825508361)) (node (lf 8707854107422429315212) (lf 8560118002699601379364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3482023)) (node (node (lf 7527046280383705464964) (lf 117658213859356) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 1130504672546062372) (lf 12148170899) (lf 12148170899)) (lf 122610110881991) (lf 3375457)) (node (node (lf 99516339626131) (lf 94566456229932) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564861) (lf 101164197019656) (lf 1564861) (lf 1564861)) (lf 8929278100447367282850) (lf 954870335063883822)) (node (node (lf 1286299) (lf 117659824472116) (lf 1286299) (lf 1286299)) (node (lf 7822338331541218279556) (lf 108862657576996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040960233) (lf 94567664025616))) (node (node (node (lf 13356032135) (lf 86871887822876) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 1130494775464869902) (lf 1417261) (lf 1417261)) (node (lf 6510223433) (lf 1044953871946678310) (lf 6510223433) (lf 6510223433)) (lf 3522847)) (node (node (lf 711647915559436422) (lf 783713205037154334) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702322573477) (lf 138001997414448) (lf 134702322573477) (lf 134702322573477)) (lf 14564368585) (lf 3285391)) (node (node (lf 7822230218758660702340) (lf 810743598894448686) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362575917) (lf 972886380290555912) (lf 4362575917) (lf 4362575917)) (lf 1892455) (lf 963880284506996808)) (node (node (lf 10551816850382935736334) (lf 116556688949302) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 44535120453701) (lf 15570108464) (lf 44535120453701) (lf 44535120453701)) (lf 1675403390463279188) (lf 954842291477331984))) (node (node (node (lf 900799099506311300) (lf 95667980976156) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 1130512368053829652) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1044953873959944260) (lf 14295916691) (lf 14295916691)) (lf 3473729)) (node (node (lf 10035244958226898321416) (lf 7527172388865490616350) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 31339772698647) (lf 138003206406212) (lf 31339772698647) (lf 31339772698647)) (lf 1826971) (lf 3539327)) (node (node (lf 118208171532435) (lf 900815591442022446) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243487) (lf 90169483231246) (lf 4228243487) (lf 4228243487)) (lf 15503777959) (lf 5756068777307456864272)) (node (node (lf 1466531) (lf 14362001472) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 134153572876356) (lf 114912455598217) (lf 114912455598217)) (lf 135805928259798) (lf 117657408552976)))) (node (node (node (node (lf 1597587) (lf 7527055291976643887128) (lf 1597587) (lf 1597587)) (node (lf 3825524773) (lf 1032288) (lf 3825524773) (lf 3825524773)) (node (lf 12249124497688531386436) (lf 747687701318516772) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2056435)) (node (node (lf 86321394720901) (lf 10469507100) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719405) (lf 16845832248) (lf 3288719405) (lf 3288719405)) (lf 9003002018649834406036) (lf 3391829)) (node (node (lf 7748434236364146507923) (lf 7896017206044386557996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416614552) (lf 1130533264412213352) (lf 12416614552) (lf 12416614552)) (lf 193520556818512) (lf 107212987940894)) (node (node (lf 101715094446217) (lf 98962489475124) (lf 101715094446217) (lf 101715094446217)) (node (lf 1613893) (lf 10066722838) (lf 1613893) (lf 1613893)) (lf 15906726061) (lf 702640715162943504))) (node (node (node (lf 4764803079) (lf 918817895323631640) (lf 4764803079) (lf 4764803079)) (node (lf 7046897713) (lf 1130537656016338952) (lf 7046897713) (lf 7046897713)) (node (lf 5436399631) (lf 1044953871812460580) (lf 5436399631) (lf 5436399631)) (lf 3408145)) (node (node (lf 2080514063) (lf 6641602572536254922782) (lf 2080514063) (lf 2080514063)) (node (lf 1482805) (lf 1130504672680280102) (lf 1482805) (lf 1482805)) (lf 9076798002144061571270) (lf 3490145)) (node (node (lf 99516339658901) (lf 112161729380396) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564851) (lf 14496628744) (lf 1564851) (lf 1564851)) (lf 7047258181) (lf 442403)) (node (node (lf 1286173) (lf 109955995140150) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 129753378816036) (lf 1630279) (lf 1630279)) (lf 1941737) (lf 783705504295010320))) (node (node (node (lf 4899086345) (lf 774704902110019612) (lf 4899086345) (lf 4899086345)) (node (lf 59926672416781) (lf 1130512367651176462) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750395921) (lf 118760409694256) (lf 53331750395921) (lf 53331750395921)) (lf 3457327)) (node (node (lf 783713206178758790) (lf 98966650126366) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 138004547862576) (lf 101716973625493) (lf 101716973625493)) (lf 977398781112287384) (lf 3309941)) (node (node (lf 17044108140563) (lf 11677384750) (lf 17044108140563) (lf 17044108140563)) (node (lf 4094009373) (lf 78074720927756) (lf 4094009373) (lf 4094009373)) (lf 7986864231) (lf 14227767363)) (node (node (lf 105014031999119) (lf 918844280247222336) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729259986953) (lf 107764488110136) (lf 57729259986953) (lf 57729259986953)) (lf 16443547861) (lf 900799095143661584))) (node (node (node (lf 9597722763) (lf 7379508363183486566428) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810447) (lf 1130534358286712852) (lf 61026049810447) (lf 61026049810447)) (node (lf 1744981) (lf 1062977069904658536) (lf 1744981) (lf 1744981)) (lf 3178821)) (node (node (lf 10035389090457605734408) (lf 116558836432926) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 93694038668630720082395158) (lf 1130517868967493702) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 9224371956932425629850) (lf 13087408144)) (node (node (lf 963857191877664914) (lf 7896161322331974303790) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819218590) (lf 14496677902) (lf 12819218590) (lf 12819218590)) (lf 1908967) (lf 6641512492847125954576)) (node (node (lf 125906229502117) (lf 7822338331533634011208) (lf 125906229502117) (lf 125906229502117)) (node (lf 119311039013001) (lf 127556637229126) (lf 119311039013001) (lf 119311039013001)) (lf 2023609) (lf 6641530511643681980440))))) (node (node (node (node (node (lf 1106053) (lf 702645113209454616) (lf 1106053) (lf 1106053)) (node (lf 1026919682161262724) (lf 116561923440716) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8560262138234951729288) (lf 130855843250256) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 2007257)) (node (node (lf 24740957921293) (lf 810733703289798684) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122169870) (lf 1130512368188047382) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1531270608053633044) (lf 3162439)) (node (node (lf 936828446616682632) (lf 783720896786710572) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1515577) (lf 1130537660177088582) (lf 1515577) (lf 1515577)) (lf 6510338135) (lf 13087473688)) (node (node (lf 31337759301653) (lf 11677974574) (lf 31337759301653) (lf 31337759301653)) (node (lf 1441187619047669808) (lf 828740400520232974) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15638241481) (lf 7822104113566684741648))) (node (node (node (lf 9463472261) (lf 810731504266543128) (lf 9463472261) (lf 9463472261)) (node (lf 7046832167) (lf 1130493675550572552) (lf 7046832167) (lf 7046832167)) (node (lf 114912724033677) (lf 8781397866791225835556) (lf 114912724033677) (lf 114912724033677)) (lf 115457101795695841518534718)) (node (node (lf 112711552868493) (lf 900805695837372444) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416622097) (lf 15570526312) (lf 35737416622097) (lf 35737416622097)) (lf 47834326425623) (lf 3490135)) (node (node (lf 46732801155093) (lf 954857684640120876) (lf 46732801155093) (lf 46732801155093)) (node (lf 516147) (lf 972854494452875272) (lf 516147) (lf 516147)) (lf 106994141370981130044981282) (lf 918841537910636588)) (node (node (lf 972861642219094152) (lf 900818889976905780) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 97926681115941660810297348) (lf 127553416003606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1067481769849749676) (lf 86871082516496))) (node (node (node (lf 11208302727) (lf 10201333784) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 137998104920076) (lf 1400875) (lf 1400875)) (node (lf 12322848423588385046542) (lf 1044926379994775590) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 3375389)) (node (node (lf 87420906365067) (lf 7822194193255813709854) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987297813) (lf 1130531060959739942) (lf 64324987297813) (lf 64324987297813)) (lf 9076798001593970114710) (lf 3309923)) (node (node (lf 99516339626117) (lf 117659287601196) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056371) (lf 972867688592605192) (lf 2056371) (lf 2056371)) (lf 15638241445) (lf 116561319460928)) (node (node (lf 103914386137229) (lf 8456241206) (lf 103914386137229) (lf 103914386137229)) (node (lf 127008023044231) (lf 14496874534) (lf 127008023044231) (lf 127008023044231)) (lf 7986913395) (lf 810727102059282448))) (node (node (node (lf 110511187370119) (lf 774704906270769180) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739076749) (lf 1130534357884059662) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399313) (lf 130856380121136) (lf 14027399313) (lf 14027399313)) (lf 3359035)) (node (node (lf 26939175854089) (lf 10603642910) (lf 26939175854089) (lf 26939175854089)) (node (lf 6936804533563976614036) (lf 1130517868027969592) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1827037) (lf 3416479)) (node (node (lf 30238650327059) (lf 963865983540789294) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362592311) (lf 114358605185036) (lf 4362592311) (lf 4362592311)) (lf 15638257863) (lf 117660831432790)) (node (node (lf 8191210140077751713934) (lf 954875276826345536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595147973) (lf 135252279214136) (lf 128106595147973) (lf 128106595147973)) (lf 2023543) (lf 7527172381168909221904)))) (node (node (node (node (lf 1597573) (lf 774702702415675416) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 13691240524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772262603) (lf 15839461484) (lf 15772262603) (lf 15772262603)) (lf 16443449529)) (node (node (lf 80999653353768227677749252) (lf 954848888547098652) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384938639) (lf 1130534358420930582) (lf 131403384938639) (lf 131403384938639)) (lf 134704738771141) (lf 3457357)) (node (node (lf 114358941221000) (lf 95669054717996) (lf 114358941221000) (lf 114358941221000)) (node (lf 4362543159) (lf 1130533262801600592) (lf 4362543159) (lf 4362543159)) (lf 8523604055) (lf 10469531676)) (node (node (lf 1261038683667202056) (lf 98962489393204) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 581699) (lf 107762072190996) (lf 581699) (lf 581699)) (lf 15906726091) (lf 6346382602065745772560))) (node (node (node (lf 10000375941) (lf 83571339870232) (lf 10000375941) (lf 10000375941)) (node (lf 3825606693) (lf 1130511267736879112) (lf 3825606693) (lf 3825606693)) (node (lf 8117504253868195217548) (lf 1044925280483147812) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3318163)) (node (node (lf 112711552966797) (lf 7896161312436369653788) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477585) (lf 16846323828) (lf 4362477585) (lf 4362477585)) (lf 12617996332616565440534) (lf 3490139)) (node (node (lf 86321931657363) (lf 954857684640202796) (lf 86321931657363) (lf 86321931657363)) (node (lf 417835) (lf 90169080578056) (lf 417835) (lf 417835)) (lf 1876163) (lf 13087637548)) (node (node (lf 972878684850651272) (lf 918833288486420532) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 125908377247941) (lf 91270471270436) (lf 125908377247941) (lf 125908377247941)) (lf 16040943791) (lf 774698304369164304))) (node (node (node (lf 13355835527) (lf 711654506655629340) (lf 13355835527) (lf 13355835527)) (node (lf 15772000427) (lf 1130534357749841932) (lf 15772000427) (lf 15772000427)) (node (lf 5436448841) (lf 972885282792177702) (lf 5436448841) (lf 5436448841)) (lf 3408159)) (node (node (lf 96217938927759) (lf 783713200876404766) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973740197) (lf 1130538757541249062) (lf 101716973740197) (lf 101716973740197)) (lf 14564384969) (lf 3309929)) (node (node (lf 6641530511650192507012) (lf 7379508373079091216430) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9224227824150015983770) (lf 1044909887320358920) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16443547845) (lf 1597504)) (node (node (lf 990895282651873420) (lf 112158642372662) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8486466154191170060422) (lf 13153894448) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577880275) (lf 79169132609552))) (node (node (node (lf 110511187435657) (lf 7527055294175667142684) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062952877763674252) (lf 1130494775867523092) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102158438002440724053245970) (lf 1044953873154637880) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3375425)) (node (node (lf 44531361882121) (lf 963857187447767070) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857884217955877012) (lf 1130537659237564472) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827027) (lf 3441023)) (node (node (lf 87421443301511) (lf 7527172397661583638574) (lf 87421443301511) (lf 87421443301511)) (node (lf 4228309039) (lf 972891878117212172) (lf 4228309039) (lf 4228309039)) (lf 16040911015) (lf 1335422)) (node (node (lf 1351843) (lf 963886874261880896) (lf 1351843) (lf 1351843)) (node (lf 128106595147913) (lf 127556503011396) (lf 128106595147913) (lf 128106595147913)) (lf 13798700558169410289718) (lf 918813497277120528)))) (node (node (node (node (lf 1597575) (lf 774702707247513624) (lf 1597575) (lf 1597575)) (node (lf 126455045701766) (lf 14228111444) (lf 126455045701766) (lf 126455045701766)) (node (lf 59928820162629) (lf 135255500439656) (lf 59928820162629) (lf 59928820162629)) (lf 15638143161)) (node (node (lf 95118293049483) (lf 900805692213428252) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 1269808) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 134704470204565) (lf 3539279)) (node (node (lf 14161191059) (lf 7379508371979579588652) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 138004280311912) (lf 3825639449) (lf 3825639449)) (lf 8523603999) (lf 10940039198)) (node (node (lf 101715094462601) (lf 918833285130879028) (lf 101715094462601) (lf 101715094462601)) (node (lf 1630403) (lf 129752305074196) (lf 1630403) (lf 1630403)) (lf 59930162339885) (lf 7379400270195359711248))) (node (node (node (lf 13221666949) (lf 7527172385566955733016) (lf 13221666949) (lf 13221666949)) (node (lf 7046897701) (lf 1130531058946473992) (lf 7046897701) (lf 7046897701)) (node (lf 8707854109071898083468) (lf 972885282657959972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3547567)) (node (node (lf 7527046286980775231620) (lf 10469769244) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308936883) (lf 1130533259848810532) (lf 16308936883) (lf 16308936883)) (lf 135804250415303) (lf 3408225)) (node (node (lf 117108525670547) (lf 7527172396562072010796) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548467) (lf 107761266884616) (lf 1548467) (lf 1548467)) (lf 1876069) (lf 11678277678)) (node (node (lf 1302683) (lf 963869284760207412) (lf 1302683) (lf 1302683)) (node (lf 8412634141899923931268) (lf 114360215797796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1958121) (lf 774698309201002512))) (node (node (node (lf 1122313) (lf 711654511487467548) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 137998239137806) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436416017) (lf 1071975469710950438) (lf 5436416017) (lf 5436416017)) (lf 3326247)) (node (node (lf 783705509597364358) (lf 810734798640676894) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702322573461) (lf 138002668585008) (lf 134702322573461) (lf 134702322573461)) (lf 119311307448473) (lf 3482023)) (node (node (lf 7822230220957683957892) (lf 95661807026222) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575901) (lf 972891877848776712) (lf 4362575901) (lf 4362575901)) (lf 7449944167) (lf 13423370312)) (node (node (lf 10551960965571011592206) (lf 14362001462) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259987013) (lf 15838576688) (lf 57729259987013) (lf 57729259987013)) (lf 13724904574675183108148) (lf 79171280093200))) (node (node (node (lf 900803497552822404) (lf 783712105525526556) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941189316623) (lf 1130517865612050452) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309215443) (lf 972891882009526342) (lf 16309215443) (lf 16309215443)) (lf 3506497)) (node (node (lf 10035389073414974177288) (lf 109961766567966) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65424767508503) (lf 1130531062973005892) (lf 65424767508503) (lf 65424767508503)) (lf 1728715) (lf 13087260707)) (node (node (lf 118208171532423) (lf 7896125293534955274286) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341871) (lf 9529851918) (lf 8523341871) (lf 8523341871)) (lf 9076870068535266164902) (lf 5829855753602429288464)) (node (node (lf 1351717) (lf 117656200593472) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 135253084520516) (lf 128107668906181) (lf 128107668906181)) (lf 2023669) (lf 9664462864)))) (node (node (node (node (lf 7158066364012550996100) (lf 95667712540696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548809) (lf 1130481580922486792) (lf 2617548809) (lf 2617548809)) (node (lf 12248998395249496195084) (lf 6789149506826970382372) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 2056427)) (node (node (lf 95117487743109) (lf 85770363207708) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416622125) (lf 16845930564) (lf 35737416622125) (lf 35737416622125)) (lf 9002984002601856041108) (lf 3424597)) (node (node (lf 1220629) (lf 98967589650476) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 1130534363923857512) (lf 516157) (lf 516157)) (lf 23623114846) (lf 783720904101576748)) (node (node (lf 119307280490633) (lf 12080119860) (lf 119307280490633) (lf 119307280490633)) (node (lf 46734412161093) (lf 101165136543766) (lf 46734412161093) (lf 46734412161093)) (lf 130307900154029) (lf 6346391609265000529936))) (node (node (node (lf 1543626759) (lf 116558433779736) (lf 1543626759) (lf 1543626759)) (node (lf 7046832137) (lf 1130538755527983112) (lf 7046832137) (lf 7046832137)) (node (lf 7449747471) (lf 1071975469576732708) (lf 7449747471) (lf 7449747471)) (lf 3457297)) (node (node (lf 3154255887) (lf 774706000950558750) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579221) (lf 1130511269750145062) (lf 31339638579221) (lf 31339638579221)) (lf 8191327264458147414166) (lf 3514795)) (node (node (lf 117108525703317) (lf 918828890439909420) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564843) (lf 127552476479496) (lf 1564843) (lf 1564843)) (lf 7315693637) (lf 548918)) (node (node (lf 10478020865789331144716) (lf 112155286831158) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5839069255) (lf 135250937036836) (lf 5839069255) (lf 5839069255)) (lf 15906709713) (lf 7379481334988652527632))) (node (node (node (lf 4899151881) (lf 7527046286976412385308) (lf 4899151881) (lf 4899151881)) (node (lf 59926403915789) (lf 1130517865209397262) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750363153) (lf 118760543928368) (lf 53331750363153) (lf 53331750363153)) (lf 3522863)) (node (node (lf 1187857) (lf 810734802801426462) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 138004682096688) (lf 134702591025317) (lf 134702591025317)) (lf 778323) (lf 3211639)) (node (node (lf 17044108140551) (lf 95665967775790) (lf 17044108140551) (lf 17044108140551)) (node (lf 12685058221) (lf 972855594232954892) (lf 12685058221) (lf 12685058221)) (lf 7449927751) (lf 14228676692)) (node (node (lf 855771350710796430) (lf 954873077803057216) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729796874309) (lf 108863999754296) (lf 57729796874309) (lf 57729796874309)) (lf 16443547829) (lf 918813493921579024))) (node (node (node (lf 13624254603) (lf 7527082315773431414812) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 1130537656821645332) (lf 61026049777679) (lf 61026049777679)) (lf 46734814781461) (lf 3195205)) (node (node (lf 79724190736521) (lf 117658348077086) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855654) (lf 138003206422598) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 14832804045) (lf 878287699444989976)) (node (node (lf 963853893275631750) (lf 116559910174766) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11806208975238779568176) (lf 130851414065166) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15638257865) (lf 684626311821590544)) (node (node (lf 125906229436549) (lf 112163608428616) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107132035209) (lf 130855172161606) (lf 128107132035209) (lf 128107132035209)) (lf 16577798361) (lf 702645109048705048))))) (node (node (node (node (node (lf 1138821) (lf 711652307632373784) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 117661435084876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8560262142083443769480) (lf 134154378182736) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 2007225)) (node (node (lf 42333143965709) (lf 85766202376220) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122137102) (lf 1130517865746268182) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1531287650685190164) (lf 3293511)) (node (node (lf 936828446616682632) (lf 783720897457799212) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737953558581) (lf 1130538759688732742) (lf 35737953558581) (lf 35737953558581)) (lf 794719) (lf 107212853215260)) (node (node (lf 10330428896601853558792) (lf 98960341909556) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1441187618913452080) (lf 118756785651726) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 1908937) (lf 83572547584016))) (node (node (node (lf 10000343173) (lf 83567179120664) (lf 10000343173) (lf 10000343173)) (node (lf 3825524745) (lf 1130494775062216712) (lf 3825524745) (lf 3825524745)) (node (lf 121510062301325) (lf 828752495148138532) (lf 121510062301325) (lf 121510062301325)) (lf 3162371)) (node (node (lf 95118293049477) (lf 7896125283639350624284) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477613) (lf 16846225512) (lf 4362477613) (lf 4362477613)) (lf 65426781003799) (lf 3359067)) (node (node (lf 29139004465157) (lf 11543167020) (lf 29139004465157) (lf 29139004465157)) (node (lf 516139) (lf 78074452492296) (lf 516139) (lf 516139)) (lf 1892581) (lf 954870334929666092)) (node (node (lf 972878684850667668) (lf 7822338320538517733428) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 117111747322053) (lf 130851950936086) (lf 117111747322053) (lf 117111747322053)) (lf 1957999) (lf 711647914417700880))) (node (node (node (lf 13355786375) (lf 10201579544) (lf 13355786375) (lf 13355786375)) (node (lf 3154485291) (lf 1130517865075179532) (lf 3154485291) (lf 3154485291)) (node (lf 12322920488879407054862) (lf 7674674288259443916838) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 3391773)) (node (node (lf 96216999387275) (lf 94568603549726) (lf 96216999387275) (lf 96216999387275)) (node (lf 93089501971846011145191444) (lf 1130533259983028262) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 119311441764553) (lf 3342691)) (node (node (lf 117108525670533) (lf 11543511084) (lf 117108525670533) (lf 117108525670533)) (node (lf 1400987) (lf 747672308155727880) (lf 1400987) (lf 1400987)) (lf 16443613413) (lf 117660831105088)) (node (node (lf 846763051944411276) (lf 109959619084342) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035945575462789314) (lf 127554489745446) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7986896979) (lf 7822230214356251344912))) (node (node (node (lf 84122371432581) (lf 783712100693688348) (lf 84122371432581) (lf 84122371432581)) (node (lf 846771849111306380) (lf 1130538755930636302) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912656949392) (lf 7674728341350577111096) (lf 114912656949392) (lf 114912656949392)) (lf 3391803)) (node (node (lf 44531361898505) (lf 86869874753566) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424759972) (lf 138003206307896) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1810643) (lf 3359103)) (node (node (lf 47832447049751) (lf 95663954591790) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592303) (lf 129751768203276) (lf 4362592303) (lf 4362592303)) (lf 15638257831) (lf 1335392)) (node (node (lf 319523) (lf 963882476215304256) (lf 319523) (lf 319523)) (node (lf 110514274869385) (lf 108864805060676) (lf 110514274869385) (lf 110514274869385)) (lf 69826975260759) (lf 109960827043856)))) (node (node (node (node (lf 1138823) (lf 7527046284777389129752) (lf 1138823) (lf 1138823)) (node (lf 127005338427527) (lf 117661971955796) (lf 127005338427527) (lf 127005338427527)) (node (lf 13758980235) (lf 15973679214) (lf 13758980235) (lf 13758980235)) (lf 1908953)) (node (node (lf 86321394720907) (lf 963856087936057372) (lf 86321394720907) (lf 86321394720907)) (node (lf 855780147877691534) (lf 16845668388) (lf 855780147877691534) (lf 855780147877691534)) (lf 119311307415701) (lf 3359055)) (node (node (lf 1543675923) (lf 783720901618548780) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 1130534362313244752) (lf 35737953558553) (lf 35737953558553)) (lf 6376054815) (lf 13087506460)) (node (node (lf 84122774184073) (lf 12080037940) (lf 84122774184073) (lf 84122774184073)) (node (lf 614467) (lf 108861583835156) (lf 614467) (lf 614467)) (lf 16040943819) (lf 6641530507245635469328))) (node (node (node (lf 11074117765) (lf 918817891968090136) (lf 11074117765) (lf 11074117765)) (node (lf 3288637449) (lf 1130512367248523272) (lf 3288637449) (lf 3288637449)) (node (lf 8707800064226900869260) (lf 1071946878650023972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3326211)) (node (node (lf 6346382602072256233604) (lf 116558702215196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 16846340214) (lf 1466419) (lf 1466419)) (lf 12618104422856248672278) (lf 3539291)) (node (node (lf 99516071190675) (lf 963864884029161516) (lf 99516071190675) (lf 99516071190675)) (node (lf 352283) (lf 91268592222216) (lf 352283) (lf 352283)) (lf 1892547) (lf 94568939765804)) (node (node (lf 237595) (lf 7896161325630509187124) (lf 237595) (lf 237595)) (node (lf 117111747289221) (lf 11006246948) (lf 117111747289221) (lf 117111747289221)) (lf 16040911023) (lf 774698305040252944))) (node (node (node (lf 11208417415) (lf 711654507326717980) (lf 11208417415) (lf 11208417415)) (node (lf 11745452171) (lf 1130485979371716622) (lf 11745452171) (lf 11745452171)) (node (lf 6510223437) (lf 972891879862042662) (lf 6510223437) (lf 6510223437)) (lf 3440927)) (node (node (lf 96217938911371) (lf 7379481342685233922078) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740181) (lf 138001057775664) (lf 101716973740181) (lf 101716973740181)) (lf 119311441666201) (lf 3195245)) (node (node (lf 7822122132367603810436) (lf 7527082325669036064814) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548349) (lf 972878683709046792) (lf 1548349) (lf 1548349)) (lf 16443547813) (lf 13087260736)) (node (node (lf 8117414155484147122316) (lf 963886874261880886) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035945575395639430) (lf 13959299120) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9224480056519836713138) (lf 900799095143579664))) (node (node (node (lf 684626317392527492) (lf 7822203199355556839452) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8707709974640019669132) (lf 137998641790996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 972886384317087812) (lf 14430150867) (lf 14430150867)) (lf 3408193)) (node (node (lf 44533509398541) (lf 10603724830) (lf 44533509398541) (lf 44533509398541)) (node (lf 9002857885867424645268) (lf 1130512371275055172) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1827019) (lf 3473791)) (node (node (lf 118208171548823) (lf 7822320302841473335342) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309023) (lf 1044953870201847820) (lf 4228309023) (lf 4228309023)) (lf 16577781959) (lf 1032259)) (node (node (lf 1368227) (lf 14227767360) (lf 1368227) (lf 1368227)) (node (lf 119311039013061) (lf 129755526299716) (lf 119311039013061) (lf 119311039013061)) (lf 16577880279) (lf 116557896908816)))) (node (node (node (node (lf 1204363) (lf 783709902341521432) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 14362083414) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 135255903092846) (lf 44535388872717) (lf 44535388872717)) (lf 1108019664322756792)) (node (node (lf 112710479093899) (lf 954848888547180572) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071961176664227982) (lf 1007664) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 9003002018649834406084) (lf 3195219)) (node (node (lf 12013723795) (lf 7527082324569524437036) (lf 12013723795) (lf 12013723795)) (node (lf 4362543129) (lf 138004548747372) (lf 4362543129) (lf 4362543129)) (lf 14967038111) (lf 10603749406)) (node (node (lf 119307280507017) (lf 954862082686713908) (lf 119307280507017) (lf 119307280507017)) (node (lf 1663171) (lf 135249863294996) (lf 1663171) (lf 1663171)) (lf 13429720636300764741676) (lf 7822122127965194256400))) (node (node (node (lf 13221798021) (lf 7822320290746845429784) (lf 13221798021) (lf 13221798021)) (node (lf 7046733833) (lf 1130533257969762312) (lf 7046733833) (lf 7046733833)) (node (lf 5436432455) (lf 972886382169604132) (lf 5436432455) (lf 5436432455)) (lf 3326217)) (node (node (lf 1171471) (lf 10470015004) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 1130537657895387172) (lf 16308920467) (lf 16308920467)) (lf 119311441649815) (lf 3440993)) (node (node (lf 117110136283283) (lf 109962706092076) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548459) (lf 108860778528776) (lf 1548459) (lf 1548459)) (lf 7315726437) (lf 13087653934)) (node (node (lf 1269907) (lf 12080382004) (lf 1269907) (lf 1269907)) (node (lf 8412670170696942895236) (lf 14496858148) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040927441) (lf 6641611572038928285712))) (node (node (node (lf 1677860873) (lf 6641602571436743295004) (lf 1677860873) (lf 1677860873)) (node (lf 26941055082509) (lf 1130504671069667342) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223377) (lf 118759604289584) (lf 6510223377) (lf 6510223377)) (lf 3457321)) (node (node (lf 783713206245908618) (lf 7379508364282998194206) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 103916265447589) (lf 16846094384) (lf 103916265447589) (lf 103916265447589)) (lf 14564368537) (lf 3195253)) (node (node (lf 7822230220957885309060) (lf 954858784151748654) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094074925) (lf 1044953869933412360) (lf 4094074925) (lf 4094074925)) (lf 7047274567) (lf 13691805772)) (node (node (lf 10551960982613777399830) (lf 786486) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 40136939708425) (lf 16375513136) (lf 40136939708425) (lf 40136939708425)) (lf 16443662549) (lf 9664118800))) (node (node (node (lf 900803498022609030) (lf 810733698457960476) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 61026184060967) (lf 138003206012948) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134419) (lf 1044953874094161990) (lf 14430134419) (lf 14430134419)) (lf 3522881)) (node (node (lf 10035389090457605750796) (lf 112160789856286) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 65424633258007) (lf 1130533261996294212) (lf 65424633258007) (lf 65424633258007)) (lf 2056403) (lf 774708755769425936)) (node (node (lf 711652314142883974) (lf 112161863598126) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8523341855) (lf 108861181181966) (lf 8523341855) (lf 8523341855)) (lf 1908841) (lf 6346364587667236257808)) (node (node (lf 3557138469) (lf 786496) (lf 3557138469) (lf 3557138469)) (node (lf 119310502109321) (lf 114362497499206) (lf 119310502109321) (lf 119310502109321)) (lf 2023657) (lf 9664708624)))) (node (node (node (node (lf 4630585349) (lf 810731500105793560) (lf 4630585349) (lf 4630585349)) (node (lf 7046750245) (lf 1130484879457419272) (lf 7046750245) (lf 7046750245)) (node (lf 12249124497688531386380) (lf 7305658340891777351716) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 14093884496544902529118)) (node (node (lf 112709673787525) (lf 7527172387765978988572) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941189365777) (lf 16845946950) (lf 26941189365777) (lf 26941189365777)) (lf 9003002017000365523092) (lf 3359063)) (node (node (lf 29139004465171) (lf 810742499382820908) (lf 29139004465171) (lf 29139004465171)) (node (lf 499763) (lf 1130537662458789992) (lf 499763) (lf 499763)) (lf 193520556818512) (lf 810742501865848876)) (node (node (lf 119309428007061) (lf 98964502741044) (lf 119309428007061) (lf 119309428007061)) (node (lf 55531042086981) (lf 108861718052886) (lf 55531042086981) (lf 55531042086981)) (lf 15906676941) (lf 6420178585559972954128))) (node (node (node (lf 4764917767) (lf 954846692342661144) (lf 4764917767) (lf 4764917767)) (node (lf 7046897673) (lf 1130481581190922252) (lf 7046897673) (lf 7046897673)) (node (lf 7449698375) (lf 8781695104366632828964) (lf 7449698375) (lf 7449698375)) (lf 3522833)) (node (node (lf 2080497675) (lf 774706001621647390) (lf 2080497675) (lf 2080497675)) (node (lf 31339638464533) (lf 1130512369261789222) (lf 31339638464533) (lf 31339638464533)) (lf 9076798002144061571222) (lf 3539297)) (node (node (lf 99516071190661) (lf 7896161321232462676012) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564827) (lf 134149546344456) (lf 1564827) (lf 1564827)) (lf 7852564549) (lf 1597494)) (node (node (lf 1279038238836817932) (lf 116553870213174) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217821732469624815622) (lf 11140464678) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941713) (lf 7527055287578597376016))) (node (node (node (lf 79791760533807327459983364) (lf 7822194192156302082076) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95119232770189) (lf 138003205963790) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432137) (lf 118761215098928) (lf 14027432137) (lf 14027432137)) (lf 3391797)) (node (node (lf 9346855575561) (lf 86865714003998) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915996881045) (lf 138005084799024) (lf 103915996881045) (lf 103915996881045)) (lf 778315) (lf 3449251)) (node (node (lf 30238650343447) (lf 900815587818078254) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058205) (lf 81373255860236) (lf 12685058205) (lf 12685058205)) (lf 7986798663) (lf 116561319805012)) (node (node (lf 999886538786652302) (lf 109957605818432) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 44535120437257) (lf 114361557975096) (lf 44535120437257) (lf 44535120437257)) (lf 16443416757) (lf 954842291477413904))) (node (node (node (lf 13624270987) (lf 7822230220953321111580) (lf 13624270987) (lf 13624270987)) (node (lf 91276186993368266130636814) (lf 10067337238) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 64327135158293) (lf 3260741)) (node (node (lf 114908697059465) (lf 963857190132301854) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407855638) (lf 1130531063107223622) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14832803997) (lf 107212584779800)) (node (node (lf 963857191877664902) (lf 954858786970566702) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11806208975238779568176) (lf 135249460641806) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15638257865) (lf 684626312492679184)) (node (node (lf 810742502000967812) (lf 918844283602698312) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128107668906121) (lf 135253218738246) (lf 128107668906121) (lf 128107668906121)) (lf 16577798329) (lf 7379400274593406222360))))) (node (node (node (node (node (lf 1204357) (lf 711652308303462424) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 963882478899740748) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443753096) (lf 135253889826896) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16443580633)) (node (node (lf 42334217707533) (lf 900805692213346332) (lf 42334217707533) (lf 42334217707533)) (node (lf 96218744414351) (lf 138003206029334) (lf 96218744414351) (lf 96218744414351)) (lf 134704470319301) (lf 3391821)) (node (node (lf 114358941237388) (lf 7527055302971760164908) (lf 114358941237388) (lf 114358941237388)) (node (lf 3825655861) (lf 138003206504528) (lf 3825655861) (lf 3825655861)) (lf 8523620447) (lf 963877533110681628)) (node (node (lf 1261038683667218452) (lf 918833285130797108) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1597507) (lf 972891878251429902) (lf 1597507) (lf 1597507)) (lf 7449976939) (lf 684626316653428752))) (node (node (node (lf 11074084997) (lf 963853888912801816) (lf 11074084997) (lf 11074084997)) (node (lf 7046897703) (lf 137997836484616) (lf 7046897703) (lf 7046897703)) (node (lf 130305886822541) (lf 891802890870849572) (lf 130305886822541) (lf 130305886822541)) (lf 3187075)) (node (node (lf 112710479093893) (lf 112160655638556) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288702993) (lf 16846258284) (lf 3288702993) (lf 3288702993)) (lf 65426780905495) (lf 3391835)) (node (node (lf 46732801187861) (lf 94566456148012) (lf 46732801187861) (lf 46732801187861)) (node (lf 516123) (lf 972855593964519432) (lf 516123) (lf 516123)) (lf 1925349) (lf 963877534184423468)) (node (node (lf 7969822186296669536392) (lf 7896125296833490157620) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 125907840344261) (lf 135249997512726) (lf 125907840344261) (lf 125907840344261)) (lf 8523735147) (lf 6420241635954756255760))) (node (node (node (lf 10134610055) (lf 6346391615862070296604) (lf 10134610055) (lf 10134610055)) (node (lf 11745468587) (lf 1130531059214909452) (lf 11745468587) (lf 11745468587)) (node (lf 12322920488879407022094) (lf 972878685722312742) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 3522845)) (node (node (lf 87420906365063) (lf 774706005782396958) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025198314593337380) (lf 1130534359494672422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14564384981) (lf 3178857)) (node (node (lf 117110136348821) (lf 11543756844) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056363) (lf 972868788104249352) (lf 2056363) (lf 2056363)) (lf 15906676933) (lf 1335360)) (node (node (lf 990878240020267148) (lf 963882476215304246) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 963880284776317062) (lf 135251071254566) (lf 963880284776317062) (lf 963880284776317062)) (lf 16443662547) (lf 98965710602256))) (node (node (node (lf 110510650499205) (lf 783712101364776988) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062952877763674276) (lf 16845537300) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728595) (lf 972885284000137272) (lf 1728595) (lf 1728595)) (lf 3522875)) (node (node (lf 44533509398543) (lf 918821190502973470) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002857885867424759956) (lf 1130531062167699512) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1810635) (lf 3383707)) (node (node (lf 87421443301523) (lf 11677466670) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362592287) (lf 130851279847436) (lf 4362592287) (lf 4362592287)) (lf 16577847527) (lf 786499)) (node (node (lf 352291) (lf 13690830912) (lf 352291) (lf 352291)) (node (lf 114912455614601) (lf 114362363281476) (lf 114912455614601) (lf 114912455614601)) (lf 69826975031351) (lf 900799098767605776)))) (node (node (node (node (lf 1204359) (lf 7822194189957278826520) (lf 1204359) (lf 1204359)) (node (lf 95668720124038) (lf 963886876946251860) (lf 95668720124038) (lf 95668720124038)) (node (lf 15772246155) (lf 16510550134) (lf 15772246155) (lf 15772246155)) (lf 1908921)) (node (node (lf 95117487743115) (lf 10469425180) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 11141341222) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 134705007206597) (lf 3408207)) (node (node (lf 10134659219) (lf 810742494550982700) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 1130537660848177232) (lf 4362543157) (lf 4362543157)) (lf 1040479) (lf 774708756708950046)) (node (node (lf 101715094462613) (lf 98964502659124) (lf 101715094462613) (lf 101715094462613)) (node (lf 680003) (lf 114359142055956) (lf 680003) (lf 680003)) (lf 9224444023324234301610) (lf 702640710331105296))) (node (node (node (lf 13221601413) (lf 10201071640) (lf 13221601413) (lf 13221601413)) (node (lf 7046832165) (lf 1130517864806744072) (lf 7046832165) (lf 7046832165)) (node (lf 8707854109071898132620) (lf 1107975676205858852) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3449251)) (node (node (lf 7526974222789667537028) (lf 954848891365916700) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 137999715532836) (lf 3691421747) (lf 3691421747)) (lf 119311441748167) (lf 3318163)) (node (node (lf 117108257235091) (lf 11543248940) (lf 117108257235091) (lf 117108257235091)) (node (lf 94905178124558540946620442) (lf 9127198728) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1925315) (lf 107214061174830)) (node (node (lf 253979) (lf 954862085505450036) (lf 253979) (lf 253979)) (node (lf 8412670172896167502018) (lf 101166076067876) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131407344877742) (lf 7527046280379342618640))) (node (node (node (lf 13355901063) (lf 7379409283991684235292) (lf 13355901063) (lf 13355901063)) (node (lf 15772016811) (lf 9529679886) (lf 15772016811) (lf 15772016811)) (node (lf 5436448785) (lf 8560226090190170095654) (lf 5436448785) (lf 5436448785)) (lf 3490079)) (node (node (lf 96217938911367) (lf 95668115193886) (lf 96217938911367) (lf 96217938911367)) (node (lf 99517816152213) (lf 138001863180336) (lf 99517816152213) (lf 99517816152213)) (lf 14564384921) (lf 3309933)) (node (node (lf 7822230220957885309074) (lf 98967723868206) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362575925) (lf 972885280778911752) (lf 4362575925) (lf 4362575925)) (lf 15369543845) (lf 918844288233209928)) (node (node (lf 1302559) (lf 14227767350) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 1769520) (lf 1646665) (lf 1646665)) (lf 2007157) (lf 918813493921497104))) (node (node (node (lf 7379382255801213173892) (lf 7895990175650529263644) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062952877763625100) (lf 1130504671472320532) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309199059) (lf 972891881875308612) (lf 16309199059) (lf 16309199059)) (lf 3440961)) (node (node (lf 44533509398537) (lf 86869874835486) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424767508531) (lf 1130517868833275972) (lf 65424767508531) (lf 65424767508531)) (lf 2056415) (lf 3506559)) (node (node (lf 118207768879239) (lf 109962840309806) (lf 118207768879239) (lf 118207768879239)) (node (lf 8523341879) (lf 1062968268711362572) (lf 8523341879) (lf 8523341879)) (lf 16577781927) (lf 1597566)) (node (node (lf 1400995) (lf 116556688949312) (lf 1400995) (lf 1400995)) (node (lf 128107132035269) (lf 130855037943876) (lf 128107132035269) (lf 128107132035269)) (lf 16577781975) (lf 954842294296150032)))) (node (node (node (node (lf 1335435) (lf 7379481339386699038744) (lf 1335435) (lf 1335435)) (node (lf 3288653861) (lf 14362329174) (lf 3288653861) (lf 3288653861)) (node (lf 59928551661581) (lf 135256305746036) (lf 59928551661581) (lf 59928551661581)) (lf 1040507)) (node (node (lf 112711552835723) (lf 963856087936139292) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 2056240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 8117540287063797563540) (lf 3342675)) (node (node (lf 14161207443) (lf 7822230229749414133804) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 138005085618292) (lf 12416622745) (lf 12416622745)) (lf 193520556818512) (lf 13087522846)) (node (node (lf 119309428007063) (lf 963869282075672628) (lf 119309428007063) (lf 119309428007063)) (node (lf 1728707) (lf 738671705970737172) (lf 1728707) (lf 1728707)) (lf 15906726093) (lf 85771570872336))) (node (node (node (lf 1105927) (lf 112160387203096) (lf 1105927) (lf 1105927)) (node (lf 3825606665) (lf 1130534357481406472) (lf 3825606665) (lf 3825606665)) (node (lf 7449747527) (lf 8560181053094384680996) (lf 7449747527) (lf 7449747527)) (lf 3178765)) (node (node (lf 25840603766799) (lf 6420241643651337650206) (lf 25840603766799) (lf 25840603766799)) (node (lf 1089970077883973778) (lf 137999849750566) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 135804116066455) (lf 3473761)) (node (node (lf 86321931657349) (lf 7822338316140471222316) (lf 86321931657349) (lf 86321931657349)) (node (lf 2056381) (lf 114358336749576) (lf 2056381) (lf 2056381)) (lf 7852597349) (lf 13087703092)) (node (node (lf 1269899) (lf 12080627764) (lf 1269899) (lf 1269899)) (node (lf 8412670172895966150788) (lf 127554355527716) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1958097) (lf 783705503623921680))) (node (node (node (lf 40133852274697) (lf 774704901438930972) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416805) (lf 1130511268139532302) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750395977) (lf 1044936275599491120) (lf 53331750395977) (lf 53331750395977)) (lf 3359023)) (node (node (lf 783713206245908614) (lf 7527082316872943042590) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 103916265447573) (lf 138004279394352) (lf 103916265447573) (lf 103916265447573)) (lf 14564270233) (lf 3277173)) (node (node (lf 1237015) (lf 963865983540707374) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 1098997065461956616) (lf 4094074909) (lf 4094074909)) (lf 7047274535) (lf 112163273293900)) (node (node (lf 10551960982613777399822) (lf 1032246) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874311) (lf 16509747248) (lf 57729796874311) (lf 57729796874311)) (lf 16443662517) (lf 79173293359120))) (node (node (node (lf 900803498022609028) (lf 810733699129049116) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 61026184060943) (lf 1130531059751780372) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309182611) (lf 1044953874765250640) (lf 16309182611) (lf 16309182611)) (lf 3547567)) (node (node (lf 10035389090457605750792) (lf 918821193858514974) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 65424633159703) (lf 1130534361507938372) (lf 65424633159703) (lf 65424633159703)) (lf 2056395) (lf 10939924496)) (node (node (lf 7895918115861830975622) (lf 918829989951537198) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226783) (lf 114358739402766) (lf 12819226783) (lf 12819226783)) (lf 1621353597059760200) (lf 6420151563962208682000)) (node (node (lf 99517413499013) (lf 1032256) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595131529) (lf 14497136710) (lf 128106595131529) (lf 128106595131529)) (lf 2023641) (lf 6346382606463792283672)))) (node (node (node (node (lf 4630618117) (lf 7379508360984463310872) (lf 4630618117) (lf 4630618117)) (node (lf 3825606695) (lf 1130485978969063432) (lf 3825606695) (lf 3825606695)) (node (lf 114912724082829) (lf 972868789983297572) (lf 114912724082829) (lf 114912724082829)) (lf 14093884496544902398014)) (node (node (lf 95118293082253) (lf 7822320292945868685340) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362477615) (lf 16846028880) (lf 4362477615) (lf 4362477615)) (lf 9003002018649834291348) (lf 3408215)) (node (node (lf 29139004497941) (lf 94562295398444) (lf 29139004497941) (lf 29139004497941)) (node (lf 499739) (lf 1130534364192292972) (lf 499739) (lf 499739)) (lf 23623114832) (lf 94568939175980)) (node (node (lf 119309428007049) (lf 7527172400960118521908) (lf 119309428007049) (lf 119309428007049)) (node (lf 46734412128261) (lf 114359276273686) (lf 46734412128261) (lf 46734412128261)) (lf 15906676909) (lf 711647910256951312))) (node (node (node (lf 9597689991) (lf 117657945423896) (lf 9597689991) (lf 9597689991)) (node (lf 10920724719606016802824) (lf 1130493675819008012) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 7449698319) (lf 828753594659766310) (lf 7449698319) (lf 7449698319)) (lf 3277077)) (node (node (lf 2080497671) (lf 7379472335485979164702) (lf 2080497671) (lf 2080497671)) (node (lf 64325255864357) (lf 1130517866820010022) (lf 64325255864357) (lf 64325255864357)) (lf 9076770979996205891734) (lf 3162467)) (node (node (lf 117108257235077) (lf 116559775957036) (lf 117108257235077) (lf 117108257235077)) (node (lf 2056383) (lf 135249057988616) (lf 2056383) (lf 2056383)) (lf 16443580645) (lf 109964249595968)) (node (node (lf 1279055281468424212) (lf 6442975286) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 127008023060679) (lf 101166210285606) (lf 127008023060679) (lf 127008023060679)) (lf 1908945) (lf 95667175669776))) (node (node (node (lf 84122371432583) (lf 7895981168451274506268) (lf 84122371432583) (lf 84122371432583)) (node (lf 130303739125925) (lf 1130531059349127182) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724066449) (lf 127557845188656) (lf 114912724066449) (lf 114912724066449)) (lf 3359031)) (node (node (lf 26939175854093) (lf 900806791724974110) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702859460773) (lf 1130511270958104632) (lf 134702859460773) (lf 134702859460773)) (lf 680011) (lf 3187075)) (node (node (lf 47830836387863) (lf 918829986595995694) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992669) (lf 90169349013516) (lf 12684992669) (lf 12684992669)) (lf 16040927463) (lf 14362001475)) (node (node (lf 999903581552459926) (lf 13422362688) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729259970569) (lf 14497022008) (lf 57729259970569) (lf 57729259970569)) (lf 134705544077493) (lf 9664200720))) (node (node (node (lf 7453250302387237781643) (lf 7896017197248293535772) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 16845553686) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 64327135043605) (lf 3293509)) (node (node (lf 114908697043081) (lf 10603986974) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104703966975552176150) (lf 1130533262130511942) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14832738461) (lf 10200834072)) (node (node (lf 1253401) (lf 117659421818926) (lf 1253401) (lf 1253401)) (node (lf 1441187619047702584) (lf 972867688995258382) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1908965) (lf 7379382255796850196496)) (node (node (lf 1026919682631049378) (lf 13422559304) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8560262142083443769540) (lf 14497218640) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16577667257) (lf 7526974227183351070744))))))
set_option maxRecDepth 524288 in
private def p23095 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x185c30f461d8c2e1872310c6170c41191e33b86468c7b19dc31e46958d761a52334c6bb0d7118b6334862c8c6b19a431a46298d5e18a2345c6d30d15195636986548c771b4c31d46658dc61992197c6e3065d1a1e37186868d2f1b9c34b465f8dce197a312c6e10c49000636f80008a471b1429146a78d86148a270c6ad09c11a9635484e08d2f1a9427046958d561382332c6a709c111ae34b846a8c4b1a54235432f8cca0cba000c625000118a631480008c5b18b40004d33836234ca176c39305d908160f5820495d718645754cef836633ba674c51119d1338e1c88ce2823306d408c45cd8c3217320e2c1b10389071e0d881c6839b06c40e6420383d6080a0ffc1eb03fd08060f58200841f07b410743b187220ec21dbc391076d163e30d858e87970e4c1e542b783e20ada0fec1eb03f907760d981dc83c706cc0f141db8366076a1d9c39107650ebe1c883ae9abb01346664d5b809a349a65fc051197d33561c88cd49ab3108c1d9426f82ce006a134c269066a09ba6abc11b0349355602283cc9aa701146a8c569199d34be2a38d2e9a9f010c109c1ed0ad6084a6a6c0431999194e33486528cff103421744c1898219fa66fc50719bd352e00280d2842307b42b78210999b07b46664d498d661a6637186989a8f32bc1bd449180a23302089c11309f11226248848887470e241d14d4580f613e26a1c04b079934de0cc8d369a83194c29186690d8934fe27d84989a7b158c1e4c393008a0f22366c6e10d99174e29e847f0ba534ee12c853b082e165269cc19b1a6f00940394d258a82123469246638dce198c1974cbd83da32f269ac18d00e5127e012806c8937126c272849e876b0e441da4d3389fa071a698c4f309da12e2697c391005e34ba16bc2d7059a0d2a2cac5870b2934be21383b28d831b8436085229a5b1744315c62b0cfd34ae1c4801d074534961c88d249a5319143254d2580663492693c565091d34961f983b48d0b1a14260c4c10aed1b2e276842889831abc36544bf897e13ac260465180a21942691c4c91a4311b425e448b8a96122c67f40d78722035a68fc55d094e0ef268ec195008201ca68dc02301f602c20bac007000605d21e2c39307890bb602583c885d30bb419982e8997b014465e4d1982da145425e4d17827613f424c45e98a4617a436086e10db534564cd817d869e0d4448d417982fa003c0bc4d139a2634545db823117c1345611a823d175d344e59d8b3104662caa688c1eb005a07f2687c3670a123392686cb9117be060c5d04d0b821e052a102c54f0409122624484f8993f0a0c30b8c9e9a13043c0a845278a4a149c2d785c0816301e40584d0582663412333c6f1065e19dc3334d0785fa1b7637586618dba1982682c4fd0705340e133826f049202ba0e5c1b10395340603c80ae95d711bc2e646d58dc21b52068c07901a11b5e0f782490035004600885308da31b4436b4a7b83da15ac29842bd95d60af453d469b8dba1a6a67fc39107ea00a41da45cb8a6218642e584f899fb0d941be4cfb86a60dfa1d0c38907411a0e36f868299f333e467d8bc5042e2eda67dc22f04462eaa67ccbad17a208745de4cf7808201ba2e3c6190b8d33d61c4853907b60e822e3c5c709f133ce087814c99e3102420d4cef82da14540f14ce599ca146a676c4fb074a10aa675c1af06da05740ea4ce9835e0dc406081d699cf1474672c38103bf1ae435d867282ab06cc0ef414f829e001c0aa407783d6009c2a682db040501d603b800300e9338e01983b099c311d400c800f097a12ec2b683c899bf14743108cdd8dca1ac2320c6dd0c81123e0f68212890f121c24784f899b713ec2174cd98bba185266bc39103d600d400d42df88da13e2168c2d105be0d2a1f1c3e3036d1b6612382648c5718ac36c4cd58a9e00d41d94cd38d5e19fa0dbc563199d01fe0db807e878f0e4c1e34ccf87260f22664c5690ae20a3a328c393199d18ce328851d0c661af2324ccc90c9133462d28292993b1ac428e4691993a1a42667c571079133362b78212842b07b410a4ccb86be0722664c6e70d61331e0a28133003504fe097813f003533161238292839313f40e44cc389f6125a1e6c393079933061c98571079932fe0f68571042932ee2d08cba8d1b11b424e463f8dce1a32094c1290cfa1b4431f467b8dc219ea65ec57104251a76373869c9977117421646a38c8a1aca318c6310d211a8635d86a28c5f18bc3504c8589fe321265cc247051d32de0408591196132d60a483ad093d32ce0f781f1069532c6123826a99430d8c6504caf8cda1916371864483c3033c0f0465d8dc61972256c469095932b605481f704d932ae1a988a09953091c1ad834a994f0d74652c1390705328e0e581c706ba0542650c2af05f9035e2a583b481ab035400680d68d7f1bc41be86758c6619d232dc6330cb5189e31386bf0a45327e64c8620993b1b4c3764c9b8506326637686598da6196232bc6e70cad325e087801a992b02a41354c9383660782648c46d0931323e3358c8d8dce1922327c6ef0d76193a372c6e70dc9322e1ad826699130e04643c6e50dce19aa642c1b101560d7c0e543858a0a14720e4c1b1027607221c1c1b103910c6e1c2831b0705320e0d68353037d32060d7850906ce075263fc40b085131f61868363070531ee2c7834509f1) (ReplayFast.packedGroup 6 0xc6a726c34104d9392e1ae83829c930d6c0fc824704cd381e0438e068b5716ac2d685309b9338d46e44cdf8c2e337a03ec1b100f937d62828df481af152c06b44ad8a0612b271ec55319e1378e2368de29c47113420e4dff8a1e37fa6cdc3571b3518961c7862488d70e3c235408986b202226cbc5131c79364e1b78d929b17011471143a380420e8a356c35f1b150b4e27e8d96807b00f435641e183660782088c2d3022130f601a8c3c98630fdc6184205806a0812723c375191a1b942898e3d03aa178c0ab84bc9c8b0dfc65780889c87335469782649c830e0c0e58079198d38fe0a281cc9c7b0dd430f4d938a16364a71dc35105520dea06bc3af09fe035a71cc513191a1b940ea82f30c3d38de283851a9c6b027c32d4e3381423792718c15d190138be281851a9c5b0c2c18d4e2b8a1a057c0ea4e298a36389e66e861e89c310242704dbd8bba36f2712c1df0a393696147829300f23692191c33b06621684135430189fe072a17fc08503810ade180832305fd044608882b69c470f9c70e4d3d87ee34f2710c041021e06340bd401180260042315c62b0ef204843c6462b824e048c3b8442188423352131c02d04c5174e31585d284c71524131820082eb05d461b4e1f8c260b9a70ec0ff004601c270dc4d10809386616c84989c2f144c0eb4e15991e0dfa551c66d06f52a3e5498aa304462a3a669c54700520fc466943bd8d06128401c83bc8b13162453d4e1383ee09921f6c54707da334e21083b28d9f1b3c66983a09bd714246f542158aca0852708c36706fd022604481c09c1f165c2ce85309c1b1984337458d8c36163427c407d89fa01f403c84f9066e072a660c1491981382e0b881730035382612682929c0f0a9c02a80f89bff091405d8dfe9c0b140c28389f29c0714540b681dc9c0314540b681549bff0a7464fc3730b52327a6fec0830d46146a6fdc4550a0a37e60418df78d4614726fac0b908aa37ce0eb86490a3d18f631e86bc9be315ec1df83fe81af152c06b83b51bdf029c0e64ded89e613b425e4deb83ae37a6324851a9bc713246f1408386b2020c0e04de78a0e14244774295810202d40834291852a0cec1484de5827634ca32dc35d0cb5378e09d84969bc305bc0d44ddf8dd6187a6eec0a1038d326e2d48c9b0c45376e024820e9bb30dd428986208cb704e40e242838506196c2224cd1816a33426ebc31d05f107fe2a481fe9bab082413e4dd386de187a20ec409083916662cf85990a6137461b4861e9b9f0c3c67e4dcd841a0a3a6e5c44d0a2d37261af809f038a04ac09b805f0dae36ba6abc1571aad371e04d808f00353716276842e9b871034217842b1b83151c1da4dbf881210626dec141093136ee330864c9b73152c1d94db78dca18826dac471023136ce10d8c429b5f027c0e2826b04ca04dc6d74db184d609946d7c549040536b623684ba9b57082417d4da9813e07126d3c14105cd3696024801a9b471684051826a9b4309cc17c46678c2e179c15786669b3f193c0eb4d998a1e10246cc4d9d8b5218826cdc11f037d366631086910889365e0a383828d2b1a5437746678cce188a6cac50f0776179c23484a89b27179c30f4d9186aa022409381ba8d27032c149465b8cb61a4a350c6a10ddd363e2b683c89b1b15340ff4d8b813e072a6c4c03103f9361e02783c69b0b150c361c02704010fae1f586c2992f011c64b4d51809635421d1c47f0745360e2a783ed0d5d0a2e024828a9aef00b410044b18a9e12c22e4c0311aed0ade2e482b69b03013424742dd80620b740fe835f1a1535fe018854d05c2080a34fc69f095135f601783b09af7153c01a83b69af3043c16c8150896300d41da44af896212bc27c40d78066035a357c02f0d5d1a9634586a49aef150c6bac2d904050f8e02883e29ae7102c2c74cf7832a33da1fec3fd004e34726b8c4e3097935be2928cce9adb14941004d6b86b632c26b4c0a30859359e0b481189acb01040c980729ac7010c6934d5f8a860802660c5dd093532d62a78202987b153c1004c378082064c0364c2d804e07f2613c303034910ce09c835d09fe0e0a216c42d09ce10ca369c5a10b810a2e14586d296e314e465a449389262dc2611c51b183b19943594bb1849e14c2249cc371762124c0218cc089272dc461b8bb3092630740228c228927124c6af8bb3184e011421d8c3d079a088c2b48c2c9ac3088c61c4d5f87d62ec26acc5350d09347e3228c8299eb0cd40e54cf18a6a15da65ac4c10dcd328e3648576994315a41e64c2388760f342b48c22987b10ec1e68569187931ee09a81188dcf007c3734c3788722eca1d1c53d074530c601485410765306e15881188dbf1b7c6188c1b044630924fcc47f13f11b8e24b84f30855124e5b88c370dc62eca06bc49301ad30de02283c68d8701143614c35881a01fa613cc37183a088c6134c2184a60aec19746e7882a33d2371c43917611b86046801a8dbf1b7c615821f18411b7e113823918311b4e2b582148d8b30d41e88c328d87158c1e546bb8362328a35cc61b18f51abe1c88d588d5b0e2c68f46ab889a33c2354c4fb196906fe0d681be83a306bc0e841d7835e075a0e0c1ad038106ee0d681ba837b06b40de4677860a32820eac1af03a9074e0d781d28417079410543bd87160ef20f0c37703c1188e30b86228c3f)) (q (ReplayFast.packedGroup 6 0x25141548f2d1e2a036c72a835d1de22cba72ace5501e225141a8830305520da41bd866d0c8a020c4594cc3875a05246614ef186ee3bc27a5c4fb086213cc24e4e5593ea3a3442180f1128a0aa472a4f4586ba3d127a4c4d7080d3bc677880cf0082076a796c9f51d1a210c47f836701e22514154835113aa0c347964f479e26009c1714f45827235dc32d4f2d86f63cb4335432b86fe323c1954f4389d6078a7a0c24d012a30d279fc36306f53cf62d280b505213cee262846d1e730e9466141fb83f60ba279bcec90c413cd60f781ed051d3cce1ae8a93028e35da798cdbb05f1367e6ec83750a26367a789c2e31e26080276dc4d71db5188e2f386229e5f11b426284fb074a1252796cc8d1e4d3cae22485c09e53084c026828c9e4f0db47354f2589f6324217ac36f0a26365c17a81d49cfb186473e4f23805600b417442138526084c14642df89f60b7a595cb3b165a08745954f218006034a78fc05510853c767768023001a02b26f7c4ff06ba37ba78dc47509f13c661a883809e2f193432081869e2b03c44c089451bfe2862787c5dd09fa3c3a6bbcf131aee0b8a789c2e30a9a0b9a788c5e309850a0e1b980bb0b52143c22784090505120634386990836137c2404f0f828e3242786c2e50a923a4264dc50f19353c2e3728d969923131c6484f09807e01b2783c51503c5394e27d8428988708cc6214db389c6125a615c4f509d2125a60cce5316622efc1148be0969732bc1bf4b45968a30ac6d98b4a968b2d14114823518313c161a98f03824206fa780c03f00860a324b2c2ab054225925a2cb41043a2d1277fc3b71af600bc1324e6386b607dc731476586b607dc3b24efd810a06f277dc4ed012601fa77cc4730bda175c7494ebd86ea144c75e8dd89def360474181da9deb133c25f404782aa011c6494ef386b6050c05281c49de301b4776802503893bbe27581549ddb008c0364eeb9dd228a411c8a329dd3289c566823d15ad399e28683751b26059475e42319cce08c41128baa9ccf2cb410c8b2a9ca7394c11382251675394e5e2823d16593736167834a99330dcc2d4850f03e632643114ca9808205ea078c0f113e92e6631d80f68ecb008c13246398526353c146441d8086123a0bacb69169203745c240f19d1a210c72980f105560c54421805501b627545e4841d11fe2cbc0ae81751731107642180550ed21d9412381b106b6036c1bb8ca904ca099c04080ab0b22282422780f90c721a1c20e4ca98b3e091c0fb82cb1952186430d8a270b5614c46e6806c9c930ddc654459f8b3e3922731c0a504c907ce2d481f29ca73a34421831513020d94151831b0cd61b9450c8d9d13012a4e27e8e628657144c67542b7842232fc107804d097d09f622980f683e702ec14240f1855603c20e8c363061a0dfa078ca1906d2036c74680f1048e2a5c5498843116627541a9830d17920dec336864505fe28242d080551ad6399c59780a906ee30dc47f815d173103c6729830314320da4746835b10861d943b488b3130227541a9837b0cd619b43388c8d0cbe191431d865503a20bfc50485a11d9e015411f81f3056e285428a827d067609b40408097015203c4705832a856f05842f382b6865702d40ee427d8cbe195c6498155016a055c13e832b05f1394e7468e531085395672a89d483a3210c4c088ff03a22752773c2b1021e0b8a767cecf13a93b962f18d968377351c0dd4ee38b4a1b4a770c4cf02da069276fcc3d05d13b762ee814105d13a3615583171d1a27522b3c5670be13b6e2c284049db30c2c1bd4ed78b4209a276ace9f05fd3b4e19d826c9da30d4c17f4ecf841226026cec50f1b393b3601784969d9700fc02381a29d93397c3784ec7899e3b1665e84be9d8705bc1e084be9d8319ac6468e6a9d7f0d9c7354ebd8c9e075275dc4b11d73139427984309d6f135c0d34eb58cda0e020f8c1f11d1132961ad83770cb6329404980a509c613a40f08ba5003533466ec8cd11c2d37162718dc49d670d6c0fc85db05c93a2e2c28e8a84df05ac1374eb1807e01c2743c0ab1d0d3abe0fc85db05d136d60b38db49d5b13242368d169d2f0dc40eb4ba5836a0ac46544b9f819e3a5a5cecb9d173e10dc5d24def828637ba5c1c2091706376c61f4eab88ba1b4a754c1f71a013a9e2e185d29d4b324c03c8e749d470d6c2cf81f904d93a86098814300353a7e65783809d3b0e942164e9b991e075a6aacc8d19d12ec61d38d54868b0d0419a834517613a661a0833505c93a5e066801a9d2b04b400d4e93856617322e9c5d307453a4617282e71d1f00c41004e8d86162f22745c4d70c293a26158801a9d0f13fc0e64e85851e3a0c1494bb199662ec41a548e186ce0d8c4704e838092123a740c1cb070600ac0584e7f81d62d8273ec2b3069539ee1c8839307fd393672682ea9cf30d2c659824b0a61399e1ad8e669cef38546754e7582aa324c02380d29ce700bc1db4e71802a05ea6aac4071aaa0ffa737c043041d39b6195827e9cd702e428881d69cd307dc1344e6784ce3996165834a9cc7051c0e64e61889e03da720c4fd1c811076227841c9ae7092c6b94e5189a2394272fc67506fd39761af80ab04d5396e05a8c9283a302dc0ae81d085a70d741694e5982ca14340ea4e578282126a72ac30d1791394e18a8bc89ca30e9424d4e4f862a) (q (ReplayFast.packedGroup 6 0x3a7e74f8c82a00f3eac6e84bd987362f62802c4f309ce12527f9c5071fe5400e27d84949e3f003c78f500182ba0db46f44325864a0c6a7ffc30506f93ff60fa8bb29d2f0d5c0df4db586a63a5a6cec12f1b6911de1b98d9c856b0ad423b4da59e6a3692333c36f0ccd36be1af8dae85d70d7475081f105d53f461b7895298db0d4c6364b4396863f426dbc5071b6e146a7dec36906ca0d8c4ad4f93969e0f6c5aa4edd86b2070274bc359125d39ce46e8d9311dd0f2e26b84cf0795359e18b8edc99f7003400180b298db2d2c0e04c55825a359a47ec5070a12140c47e4b87891a394a3d2c5070a121e925adc3671c552d661b38cfa816f02dc74b4b2796b214721d9c5710a61039e28486430c8a323435981d701ce14720bac02f076503a65c38c5c81c705d40718b2701d22d6a5b9c4271ce52c965b98fbd164a03bc5bb4b4d9f262e1c0778b2687632d3462f8b49047a3152019c03307612e1e7c98b8696a331b45a84ffb8a0e339a7fcc35319cd2d465a78b5116a92c8e29283ca81c7037c0718b229fef13cc27384989feb0d640df4fab9f561bba7f9ce270a3936de6db86b09fe30a9415587b29fdf077c18d4fbb83d63eea754c35b04ce3aa41354fed89a610127f5c4d708093fa65a282d515ae289c7f3c229156d3bae1b48cde9dd33bac7744fe59e4634027f1c3411d090ac600382b1026a3c4a549c35d152531ee2388c7a9fc3015c0c44bd1965e2f441148bbc9fbf0f7c6374e4586b23912697c3a91a5d3bae775823704762b9a7eecea107053f6e0408c7586a60702636cc6d18e20f5463a4fbb83de099a5a8c3d316a131b61ec83df18d93e967d282ab1f753f66258842c9faf3c8c0584f9b86ba3a840f88f9a9acf11d46b34c6b99aa0ebc671854b05d12d365a6823704722d525a6cb4d047631aa29fc53f0a860b927d8cfb107613f561a888c49fa7226c4f480850fc100ce01a80329c53141c7144fb186ba050c01781c49cff3ec473f4fd19852310410d8b489f9f18141754b4786ba07c417382e503d63a825a1cfcf168e085c5a14fcf845a088460f4fcd89fe10a27e5c0eb1c213f260ab8de89f8f0d8c6724fc5966e300411a8bb283a7142431981d29e9f3d3c0594fc3813a006a63dc2b118f5359e1588d669f830d0419a8f469f7f30f424e42e199aa0b827d6c2d91f593ef65b980e301ce2cda7ddc79b054a3e927dccc3d05c3125c17084949f6f11644ec4e7986b639e27dac9c11cb227c274ac02b1d2931ce6398c7707b22d4a004c0090165151e2a383ae9ce7151c7394fb3804a3a540394b63804a0baa590c30306fd03ae1a9835110c103760758b2116c6037459b4b2181c203945904f2d808a2f36013807096b319240ea40eb96ee2d640758b2496e72dcc7968bcc9bd314246f481d49ccb009c75842d585aa3992726c1a305b206a2019c35b005e00cc726429d8f3a0a727d8cfb116c603a459b4fb181da03bc5904faf86820cd41754e7f979a39fc59748b784322eb2394c3510e511e9e3d388b69f5b335416d849a9d130d740d88cb399663a241a54fab8cd214727c9c0e301ce2d4a14ec8bd11960a743cf48b79f26241415387b88f4f0aac3d3430181420c023cec79d116e0a8c3cd479d85360aa43ce4fa998c22da412d8c289f4f14241b38df29f4b22f4153879e9f4738540eb4fa186e237aa7cfc3651e3223127cec45b08b225aa6d5c36b1b553e6e0e6801b1f33139408c47a7853e0a943d34f9786a21ec27cac503095139c60068e709f270a8414c87ac9f23003c00181529ea317547a84f8f811232bc78c427f8532091413f4d11987a07fc688842c85f7198417d42c98b9e0b227c6c2af1ee93e2e09d81cc9bc713f46f14f8989fa072a7b8cf7113693e1e052813703893d761b18f5c9e4300147904e6f9ea632a236ec02700d90bf6157836d05f9111628780bb0889188e1b785e70c461b746d5420f841e39bc02681a09ef713fc09b8f7a8d7f1afc6c94da78bba369a7c2c1651a0d3e0e0b7803f03513a1e1af8e8681eb02e407a4e3f89fa0d7c0528e3e9f030dbc3114d8d8a2a34826c4cd8d03fe34441028d891e953dfe00781509efb00c41324f7b814e071a35cc58d0d713de62f685ef0b31172e2b685ca9eef091414e82829eeb09141aa832e9cbb168472e44458b521112164c11b05913d761828f5c9e6f005400780d286570dd419542c7855e0b1a2e6c3691e6d11de23b85cc9ee717dc30185cc99a332343728cd08c47142c3114ed586a63b527b8c30513a93dbe1888b4b1b351116204844f08893db60b08d06864b0c9433546778bce19da7b5c5630a61341e1b785e71a0e364a7b4c3751cd53d9e2a482849ecb00b47b1c54304052bae2ea8aea864b323470b4285804e080a140c285064a0a0274ec45d1d393d8679c84f319d93d767ae86769ebf15947414f5d9c1a0dea7adc357024e06fa7acc36306fd33461ba8cd09cb30db472c4f5788da34626ddc645037d32d601a8cb485fb059428682fd1b7607527aac03f01a526664cc898b061e26fa4ccc307061626627a9c007001e01b27a8c5d90a613d3e016802b05c53d362768c929e5b03945974f0b9e1619aa78fc003029933ce6798f129e2b0b9c01882e49d1b0a4c147804901a13956289837503a938e61ba8e389c2f0dd470b40f1943227d47468f1f01e2) (ReplayFast.packedGroup 6 0x12cc01b85770d8e1a0c01e8ee90f6e29fa4abc4b315e62b7c11c8ace9193009c57885390aba00dc27484f500ee125458b85770d921b1c33d8683203a00f453a8a8705b234223dbc02707f234722fdc0311ae9148e2048c1c896716142bc8543006e186c30c81eb0ea614c217bc347066e12ca0fec57d0a61064e1d1847f1a5900de0fe8037196a0f3c258820f1a4a2a8201bc193006e2a7451083d5153509de27b84e90856098c214420f866e13a41a184f50bba387c24c41fd954a00dc0c98a9d07b228820c9c037079e0d1c19b8027032609dc7b181fd196a080c2a4820f15fa405480982f700ea12ce07f826a85ef010c55e819f044e2b82107c277196a009c7b18193008600dc1e7820f0aae03fc03a8a9b07a62b5c589819f0a45083e80a820e84ef064c01f803705ee004c30d861903d609dc80a85fb15f2296457e8543096614c22fdc193006e0bdc13b90150026186c30c81eb041e150c2bc853084ef0f3c19b8343187a335425887b700ea050413b8ad5033e295213bc19300860bdc1cc83cf187a2f3466a87b700ea23242fd84b1007e01044ab82768bf72b040cf8ae484ef0f3c03a833f068e0a345268a5b07ae2974552819f0bf613242af827692af23241e782f7187a2f3466a87b700ea0e6421c8441161a157c5528227159523261e7803703260bdc61e8bcd19aa1edc03a803f15f229644ab8afd0967157c25947b7868e0cdc6d144b388762c02253c43714c50bde01b83cf068e0cdc17b807501fe2a7425383d3153630f4669826a87db0fb461e44a7806e064c01f804300822a7419f8347051a004c30d861909de13d40f584b315122a042a185310ac2157c26184a70c262a1a259ca9d0c3618640f584b3158629442a185310abe110456344b3953a0cfc1a3828d0c36186427784f503d612cc52f8a530a8614c42b0855f0986299480c8a6289672a7430d861903d62a942a185310abe110455442f7867e064c01f84ef0082078c0218013006e186c1a3861903d6017c2598a59157a2a0c4ab8afd0a8614c41468ad10ac209cc58282f70f6e02e44644957832600dc0218abd044e2b840cf89568967064c02184b307a62b2c181822715cb0cdc1a18ac11576066c52a4acb866e0d0c4ab819f03362b7c52ac48b05cd255e01b83cf09d213d48098ae5096201dc70c44b383260cfc01f84ef0082010c01b834709ea0a342598aa50ac2157c2618317094e2b6c2208a52894f09dc5458441149909de13b8a51043e295213bcafb15722b2c56384a705e609dc4ab4afb8882087c57445239586087c57344b3867e0d1c0c9803f00860a3402f80130c3618640f585310a8607e43d38ad68327009c01b83cf068e0cdc0398193072214ac1008203096638741358523202616ec5894523879e01cc19b83430a46181c552901707222a6a259c3cf066e0d0c32990150a46181c57e820f95e60f445844193879e009c0388073068e13dc19b83430326083c2598afb1a8232d2259c4f7068e0f3c01380710326083c00a8073006e0cdc1a181eb0ca634e40cf84b31b8e35dc0fe44b3804e0f3c039803709ee0d1c0388193041e194c0cf807f018a376c2598a9b07a22a72259cad315c6087c55f420f9c3a03f403f4193804e0f3c0398071068e0cfc1a184f503d6006c2598afb1c3a03f42ab8fb30232064c109820f15aa2b9410f8ac095f70f3c0138073006e13a427a8653196a36f4258465395e22bec1e88b068aaf0d1c19b81fd0406152413544b39a3a34e408c4037806e2a6c1e7855709663cb41a383370ca53506245852294773cb42f48347066e2bcc329cc3d1b4633522abc0370bd2155c57985e58bd207ac2a783b30b972b0c1108ad68aaf00dc1e7823b0452155c3288aba8aaf07ac2a783b3156d12ce0f580371456153c105c3b3144a17a43298a32806f0e4c30d834709ee18641a484ef067e13a40f58389204214e41ef84b30766172c29885510ad2155c01b804f009601141e18a1f052e286c5128a3b146e0bdc13d81e512ae256c10585a70bca35022abd02107be07ac25983b3079e0f6c2ab8d6f944a194e1118a268aaf07ac1c983b3068e13dc1a184f5004e3cb410085571a3a34e408c801b1b8e01fc07e8ad304462afa2abcad504462b02291cd39033e0b9a259d02107be0f3c2a685490a4a14e41c482ed1ade00dc0278051008a287c5128a31146a28e450d85571b0628dc2c3827b0a4612cc51d452383ca170c17b85230ca6082a811c393068e13dc19b81eb1b1601cc03f826b003631540fe50218bd22a9280fc34709ee0d0c27a80fd01fe01fc00d8fb30232347458945e983d6150c7b5456d8b0e17a2259c6190ada12ca1d9c61b0c320e4c1d9496393e616a44b14d79806235e280ec3d307450fb601a8347066e0fb26c1c61b068e0cfc2b48d51051a16ba1f6cd8307da09aa7b5c61b0c320e4c7b5501b882e0e82259c4b30be1406617b84a704ea255a6c3c4b51b0d405e1e98a9ca02b40541eb83db15d9405657c83d315dd404e57d83d315e11abe357826aa023132c25c4d09831a34225e6c61b0c3207ac1c8854f0a612eae0218bcc846b2cac11a82291755403e71b81df1eb140361b3850919cd34ee05c84551f4d126e24d846d1a6a12542718dac9a6b01040128d348d9f105c00f86cf1a75402e5d78bbf04362cc2804c30f06f9)))) (q (q (ReplayFast.packedGroup 6 0xe2429d85430a4217240c08a71093a2c0c1d1847f0cf207943ad853083cb15442af85610aca2c045828abd0b0e170c0f286268a430074570801d046e2b42260c2970bd22b5c1108cbd1585064e5138cbd03250f9e1f38d53155111e611d8fe6852f11e454b41818c3215346bf818084f7009c2d28037068e13bc19f8bab1d6201c455e8a59052e010413d87bb03c602e44664479953e07f42c882db08f2009c02283e71e5a03f417b90231646080223cc2db0476088c65e8a2485b7007454e41fd803a00dc0fe8aed15fe152456885bb15fa0b6c516802704060ae411c8ae100ee0b64581803d14e10b6e2dd8afd042b08ec56841fd83d60e4c2f481fd163215241d98ad7158608845198027008a0f9c796901f040507f60f581fd0766152432883e708f107f654b819384462a420c0c60b05b500f629c83a30ba619ec2908ca2803b064c2ff801d007a2c240c08b0f03fa00dc131854915a608ec11c8223145e2b8c55f80271a9a17ec2ab8b110cfa29ca0fec193007a170400e81930bfe00f458485390aaa00dc569823b044628bc55f8d4d0ad62c446c0868515090606569823b047228bc03b8ae2807b00740c985d10326007401e85b1161a110452d8f5f003a064c587803d0b622c3456985ff006e0d1c19f84e909ea2afc1478275043e2b8c2e48a73093a11fc4b6873103f900f62a1801d0bfe064c13b80370c3618640f58b0b0b662c342ad8587007a14c42b0856516222afc0c08a451eca2b4c1108a2f0d06110452d418183ca14ec1c5853d0cf2189c2e18b070c0e2c3a01ec00b1abe00740c985b304ee0d1c19b826b007a183c571403d95a6150c005820300260d1c19f8237043e28bc55f86830526085200ec5ff032609dc01b861b0c3207ac00e803d0a86157c00885310016357c10185b1068e0cdc1358181082600e20c0c00b09d22b64299828b158a088451a80fb1dda329c680403d8bfe06042098415007a2c641318a46807b00742ff8181082a18d401e8263098100f600e85ff0302105401e4181803a06043408263148e10e431a8a3c8d03060400e819307721a0456b8a470872297c1458ac30442087c5198ae7007e03ec36e86c71cc91a0600e8181007b18d421c8555006e298402e8a530ad608ec50d8d4d1b0229945268d59007918d60c983b905160e840168681156e08ec11c8a250c6a2ae2340c02d03260ee41148223044e289c5668635807e03ec36886dc8743290c1118a40830317fc0c0803701de2b5a0c0c1810bfe00740c98277006e02041a3833704d610e41dc80ef1632297c12c828b12662b0c1ff821f0c222b9a0c0c5ff0872007401b854901de2b5c0c08a5f05162b0a0c0c5ff032609dc27484f50442087c5198ae700ee17ec58e849d14ee11fc501405d94be294c1118a50803b17fc0c98277006e186c0f58437003a2c7c13185490b46292c20a805d163603be2aa8b7080bb186401c85790b3100e62c2874e803b10dc2ff80370a76104c36a8a37007200741d086810cf618d436487b715b603bc11b822100ba2ba456385c91ab629e40c08a8a8f6f2c6c2aa8cf08dab164421b819304ee17040138347066e36147b1843914c609ac341c03f004e13a407d8d01194e1b7233ec2b91d4d17fe0c98aef0d062bcc33e8af50b6217fa33ec19315de17fc33e85910d062bcc2a1861b068e186419b81eb0abe14c4005820104d61a0c579854303d6186430d855f0a62002c101820105162aec008819304ee0d1c2748acf044228ac07d86dd194e3aa233ec1930cfa2bba368c0710d8f067c1ff468383262bbc21b843915ee295c145819c8cfb10e452b45ff886e2bda2e8c607160d07f630d861903d607f22aec58507fd14f600f901a8a6710e453044c1887228f20fec54303f912ce2c28e7a85b70b6c61585e088f328d411d8ad8877b0ef455c8239156d0ef611382231599067655d8223159d064e0c98a21032f2a6411c8a968327064c55685ff09660ee458985551626065c5188af1006e13a427a802700ee125458b819d14ea34dc16c81991efd067629c84c0832f2bc45898539006e13a427a8463080601dc24a8b17032e130453a4197804e0b640cc8f5302a1064e25983b912ae065c0c98b131192100a0c9c19712ae157425980370c160fe41de8193146628e429c85770d921b1c33d8683203a00f450e8a1f0bf606746bc84790ba1064e4ab8197077a15742598037032617ec0ce8533154a1b4436486c70cf61a0c695803d08f235e453f419392ae065c1de860b096600dc33e8b1d14ee14f42e181928cfb182c2ae85390da21b2433d8037047619f41d18adc8cfb08ec53643bd87f212cc5798a2b04762b3a0cbc95714ba2a6c30584b31502065c1de84791af219f455546d1806e15da33ec47f14cd0ef633e853909662a040cb87b70c16157401b84e909ea17442fd849d077a28e450e84c189820e8a1decd2b09b20ef433c45d1806e14946c085d1147208a456445d18a72170c2bb86c90daa174233ec4b31502065c3db860b163a28cc29e85c3150619f436885d108f211fc6bc8a76950714f401b83a31a5629dc23c8d7895032a9401b855d0a7215dc3638683007a29fa342c685007929762598b1312ae2324518ca3104762b524abc957154129563678a4692af255c510443d887a1a5a510c4b31549255e4ab85390aba) (q (ReplayFast.packedGroup 6 0x4c1c88c67091e087c62543d787222fa41e683d318110f361c98bf6877b0e4c1c883bd07ae316a1dec00b00260e841e7807107260e4462d83cd01fa16d45c2844118c50ece1c98bf707220ecc1de83d798be0f4c62c43bd87660e441eb83cd079e002c00983a100e20e4470e85bb08c209a45b48c59077a31821ebc3cf0766004c1d083d71c3a16ec7d443d787220f3662e83d118b10ece1d983cd0b760f5a1e6c39118120f4c5f443b387220f341d98c08879b0f342da83d7802614b41c9839107ae0f44362821707c90f5e29680131766085c2478c4c879b0e841e7801307220ecc1e683db1c3a09a41eb43db8c1e0f6c1e88bb3045631a21edcc330456319a1ebc3cf0a5a0e441d983cd0016004c1d0807101fa11841ed821707ae0f962478c4a87b730ec2208b7e87af085c11583d704ae09545b743d7879e14b400983a107260e4439183bb07361c9c392849b091e182462343cd8016004c1e783a100e20e442e08c71187231e470e846104ae09a45b683bd882e1c8a1d9c3d3045e30ca1d1cd4909050e861c9839117d22fdc1ea8b3886930e4c1c8858509ae01ac20142f7899e3462173c50906da2c9a0dec121072a0e4478181bd06b2020465d872a85b70ddc6494297886e305213dc60d0b7e2ffa13bc393072209dc5f283d717d509de1e883db17f1098e23d8696844f0e4c1c884630ab90856359820f8a0a146a105c36906fd079622484b2833f191c270419d89e6394a0c9cb6b1766095462e412988fe0e8c160812881a311b46d98dac80ef2ed45e7822d167101766048bff07ae2fda01cc43916f900de6048bcf04722f7a00ec039006e2c1c02e801d196a01dc2ee80d0830332d42ee84b080ef007401c80770a9e17ec27484f5093212c4068c45d1af501de00e805d07de0fc4774405d803a0cdc2a78c3d068e10843574039807200dc54f403987da007201bc01d196a30f401a83370686112401c803700ba0fd4245848d19aa0b9c0cf807300ea00fc051810680bb017400e8bcd00ee03442b783bc81a301dc01b805d0aea098c00e4077806e00e400e854f09d213d403b8226806f00746bd854f007233fc01b8c3d0b422c5202ec039006e00742a78c3d09d213d406883f707ea2c6402e80770bf612642d08d7a80bb00e400e80d107ee2b5c02e8afd0a9e0e4430d861915ce087c5618a7b0301034601c801d196a30f466a84b103260d1c19b819d028203420cec337068617741734193803a12c466a80390a9e30f41a3833709ea01dc2fd8d3f033e03466d1807480bb00741cc83e5147500e600e803900ba03442f2801d179a2bf42b28ad104422af2068c05d0072085400e8cb500ba07ac2a783b30aea067202ec01d0072153c0f5820b145900e61dc8449003a2f342a783910c36186401c856514f60174202801d187a11243698cd480bb00745e680390aca18447744039803a2f3401c83b9006e112461e805d0abe2c642d0819319a9017601b801d187a10dc58f8b1b0b0a168466a40398aea007465a819d1add00de224801d179a164401b820f00ba00e45168037041e01745198a2703ca00dc02e801d0a9e0e4430d861914f609da02ec20f003a30f42c88347066e09ac5e6829704f615ac02e8afd15a2088c55e405d84f6007461e8591068e0cdc13580d1179a15ac107843900b909ee00e8c3d0b220d1c19b826b04f60b6c068c01d196a00d41c8834309ea07ac068427b803a30f42c88347066e09ac14b827b16010a5e00e8c3d07ca3cb40518cd484f7164400e8c3d068e0cdc135801d04f60f9465a803507220d0c27a81eb08762964068c03f01f601e4068806d19ae09bc74a811884f7007461e8cd501463cb413d420f803a30f42c88347066e09ac01b8bcd196a17a42af829707ee30c425880a300ea050410742db8872129a14bca2d04ef10dc51b426399b232d2113c5fb09310676029834706920cfc774823b1fd1064e70d8d7a830310dc58d40378b22112400e8bcd006e17a401cc5690b8100de01b803880a310dc56d4039955210dc54e4037803a2f342b5855f006d00760c08449003a014c16d85e9007215c40288651079a132c2034039803a0b6c2f4803788f2172a00ec181089209dc00e8037068e0cdc0f581930a8617a45768a2d004e36147b185b915fe09ac209803916021a0c0ce40398c3618642af80390a61064e0c982da833b10ec52c419383d6064c113819d146a15241d98d6e83cb088c512419d833a2a9c1c9861b0c3207ac2a483b30a6215a456d8223158d06760f581e515ea15241d9819c83cb00dc2a981810a7215dc364867b0dce01140138393089209dc0f581e504c615241d983a083cb0cdc2748a4903ca10ec530422783260e4c0c0844904ee00dc30d83470c320cfc0f58b1915e628cc1318549148e0ecc2988ad7082a2b0c2b48b1b051e09d44b583e91625064e0c98aa5153632f40c08413004e16441c9844904ee00dc30d861903d617042b485310a9a089c5608ac9008a13a427a83e91a7229ac24e89f8844f01141118227159a2b541f481fd833e01ca0c9c1931465079607d80791a0201b400d812b0705060600e8037153e07f42c882970302079457e8af3146614ec54b8d8b14aa0f9a0f2c5e9145a0fec6c285b505ee09ec5804181852e2a7c0fe801d006e186c30c84e909ea07ac2608aed15fa) (ReplayFast.packedGroup 6 0x2430683ed15aa00740088a290456288a008c01d045a08dc5584009954a0fb400e83370686002430082e480130fb455280110c1a0104300833709d213d40048541005230c41da8499031a01bc1808d0a8013002c19b861900a2007430d834709ee13a42dc85bf0afe15e41338429057e34d429883db0706005c004401187da18342fa8010821f0c3419540518c1a0ae430082bd004a0cdc27484f50bea0044020818d021e342c0378151060230c424a4011801613d427784bd07d60cfc0aa801d0c360d1c30c85b30b7e15fc2bc8e85083a14c4008801701b2124c210805115a10af600e82bd15622ad41608a68857f244c38e8f6b0ca50af615e82bf058629ba1edc01d07b62abc521825b15b1108611582171571104e7ba866c87db0fb454b43db803a104c1ed8ab28827095c12a8a4887db183c552822f003a2a321edc259147d01460288ad2879b11541c240e786ce0d4c0e0864501ce3ad21ddc3110aa50ece1a0833505c50e5e00580911f850e4e00580990dc10e465e88391167608845e243918476088c5964387861e0d26152831a840711dc3278ce8837b0aac18d400b8016080c26b83490d621da41c885570379080e10187528693002c3b78c8d070e0e4c1a48f690df10e4e1c9800b0e961da43b786e507ca178c64683871902055c77a83690722155c0eb81af0c42080c30b8751094a10fc611438787221c5a101c7690016080c2678386872b0aa478c439180160f343b483878ede16bc28d86b10dca1d846c9873c84f71a6c34442778a16185c23485170d621b9434e861f0c3a12a4193843c80171da43a5876f00161be415587031c9e19cc3348e36844f1b9423b41e59c6e077c2ae41bd83ca14720bbcd1f0d6503fe0658377198903ee1a7831106fd03be2d48db680330ddc34940138a2a0b6a005c74b00260f3c3b4820301f613640778479098212840de8393070e0e4400586f30eba1d5c1cd827b17ca2fbc5f385f70c062fac2ad85bd17e62fc429b8bed0b8615b2005c70300261da41e780ef08f2130428385170d621b941ed8013079e1da410180fb09b203bc23c84c10a0e145c35886e51ba2178c6468393072e002c27184c305b6055c64087168017004c1e78769040603ec0778479098209ec2a8861100320e4c00586bb01fe104c186873c81df03bc38640fb8026080c26380fb09fa0b4c1c883970c06127408d874b0ed2004c101860d04ee147c35a86410e06016c0c583110e6d03ee077801304060e4c38287070df618441dd831517b503be3b48013040606e407784c70b5e146c301860d0d621acc2a882770dca19143a58c8306a6046c0e084a70102108429585bd1ad61742077c1b900260f3c1c9801900160e440a680ef0dfa1d0c0908b8b171a0ecc1e88461171d03be00982030ed2183413b851f0d6619141f640138ed20e4c1c882270e9a1cfc00984630b0a100407785a908721cba077c1bd07260e445fd8bef1806304407d80ef16cd004e23184b30e221bf40de83930032004c0bb874502be2e72113c5d30ea60e542658226872b083c3588c8d0e060e5438b45d38ea61dbc1b484631b6e16a439a8439819610e22e8c3db0edd15761a9820a887310e40de855c8b97027c13245bb8a0e0f9a2d8c3591e050e563b7876106ea38aa10cc6df043208ac1178217189108661ca8219188516be28385030ec515de6688c9c81f703ec21c455d8aba300c2208b76887306f42ae843708722dea29dc53b0d9d15760de839317ea2dd421d8bfa837b06f43b4452f803a09921cacc3f043a315a0dec1bd07290ece1d9873e8983113426041bd837a11343aa44c188a21d3a259c4cb09650fde1fb8d9a88431d543b7870d0e56141c2ae41bd837a0e562d2876f19be0dbc39e41bd872a0e4422481bd08523f3421684c11ad21084386452d816a367a210c4c10102138c2d2852f0a5a15dc2d782db81960b6a0dec1bd08921304210870c837b16840de85a50ede1cac1ac85070892146c6fe8db70d661be41b986450e6a070406585878102041a0dec5b108921dbc38b837504ee1d4c25984cb09ae13443b087030eb638ac69481bc8aef1dbc38b8dd90dd21cac3228edc88430e541c884208acb0204082456186ca0e022afc1211df915766fb80888aaf141c28487188aab00741a3833704cd108627f842087db0fb4641455396b6323c708455184ee0e4c1c88be717ea0f4c600454f86a64032246c35f0919148e23485228a9b18cc5ad453d854a3c6229cc1df06fd14ce231806b021114ae6418703023e1cda290c4e30939146628c86a31b35130622a86f8894f0e441cb84fb0939126e2ee84d51cad123604f8cb0879b0e4c1cb84cf0a2a0f32245c1f5054a309223dcb3516660f4c59d4479872a0e4427f846108430284215441789fe02840e6441589fe3772209cbdb16620f645f043d587aa2cea1fdccaf037d0856322821487ef1a8c28f43f18d661a1c6df43ed8eb6048438142318462402a1f3c4590a390f962838dd087b711dc39a43d7845e085c62843cd82da12ea1dec3771c010ece3a0839b0e850e86271838284070f34295800b0766080c00983a1079e01cc1eb8317077a01c41ed80fd0b6a358c1f2821f17bd0f96629844117010f6e1e7800b00260e8403983b3077a14ac101852d062e0f6c1e88c69091e087c62643db8a5a))) (q (ReplayFast.packedGroup 6 0xb0c0f1425d9526051c1ae8f3304ba0b8a21bc0f10fe510a61b48617048a0d442ff44218d4619f220ec38d071e19921fec57b080d0fe62c2845d080d0fd61c98cf500fd0fce1b984550aa50fbe1a886808297006c0a5815101263e221f6c35f03950fa6065829087c7179c12f43d187a20f8c3fe812710690f8e08f8123113d0f4643c881f024226820f5c5450b1603f2015c1eb0055018e0f58062872707ac1c9439783d60e5a005c1eb00150f3e0f584c285d707ac17543cb83d6129a1d0c1eb08f10d0e0f5843c865707ac21c426f83d609ba172c1eb08510b0e0f58420857f07ac20e42bd83d60fb214bc1eb06850a2e0f5832a84b707ac172413f83d604fa12bc1eb058507be0f582be83db07ac15e40fd83d603f200dc1eb003501a6034820083d707ac3a381ef04b507ae0f681eb04ad08e60e281c70662138c0aa41ef854a07ba116c34f0d01088622f810a843f0d3c08742178bf22f220fec35d060104a66758c8f18f90436307839080df282c17f88b4807307dc0f8403587420552010c02118262f5c11d8223167e2f1c01a8d4f182a00e45fe83e9181d00e601a8437180e0fe460740358042304c01a821f167d00d60108c13006a0a2c5dd4035806a2f1c02180211826009c5eb81fd181d00d60108c1304462f5a010c239178e085c607861304422cfc60783fd174e01bc5ca810d006a2fcc010803917c6060c09486d080df08e45e385c907de2f5a01ccc0f079e088459f80391776009c0378bfd008a158c1e5807280df088459f80391776009c1e7803517e60f4460385b500de08b2110c239044100e611c8038845b08b45be42398daa358c11c8b3e851708bc5eb423997c608dc5eb421f84762f5a10bc217177500e610b8bc6806b2f5c607821f16fa0a2c01f8297177600d401c8c1307ea07f611c81fc85170a2c59f4297807208bc609421f85162cfc14b8043197a087c24742978072304c1118bc6851700e411d8c12843f2ff42b5822c80732f5c01c8bfd1a7a2cfc1f1828a8073087c5be8039052e301a01cc21f00710a5e2da822d8882305210fc21f007e012459f8221978e08845eb421f845a2eec01a8c0f07e62f5c6938bc7043e088414b43ef843e2f8a14bcb3f03fb07f45f1428b84422f1a116cbd70516301c1f7822d167e00a4037428b842e2f1c5eb822d167e34f4145829717f9085e10b8bd68dab184c60746d18c0e305a29bc1dd03b6138c29b46cf800e000c0bd46c78cf2366a362ccb508591aee1a98ce48ccf0c141fd45959c6a36ba034c01d00d10eee1a783ba8a8706cc72445358a6a165225ec515097900560038014868b0cec1a242858a860a122cdc59b1ae5151e28586668067151c01944c386ba130a357c3391fc51a6e1a78f5c83e70dcc0f9469386e6326a345c4d51b7919ee1698fb085ab007416a4347862e369a1a2c3470689186609d8e86872b0d9c1ca45cb848e397224dcd67187a126a29cc5390a3514b66aa86b0851f028c76b41ef83de1d1c14f873283df1d1c29682ab0dee07bc0f585cb051e0d4c384428f8c321c4c147876a8b970d7c2e5428f83da07ac147825906620c0c7dd85b9043114b60f687210cf60a7c37a871b0c321c3c396872904b20c2c38f425984b23842147c1ed03de0a3c14685a50a591a261578f848d0b191435983cc8a9f0d4c1b385090a9e0e040708e9a8d070d4c74f468186d23fea33ec35705fd19ee15582a70e4119e632286b31c5d09663358c8d0dca18f212bc60f19f1095612a8b6504b22d7c12b8b608ca71424675464f86a62d2c782463d9c2e3cf46ec46358a120dfc636866b0ce60204646866903ae147405a86338892041230cc1ed03de0ddc30c46278a0e188230ec6730cd20f3205bc509016d186e37484768c33032c146460b9ac2307a11acc8719f9086e11a8b2b178a086c5db460982ae341a2ffc32f154517ee1ab8f6e84b717ec2ff425584b22ee412a8bd284b3096c12c8bac8bff07b40f58baf177e085c5e445fb83da07ac45b8bbc85fb0c1417e43db85260f6c14645f7889a1e822f4c2931e6a10822f2c00d000602ba0eace1503a9178624d8cd51acd137e20d84df0905174e1b2829b1f1d174622d851e8b8f116480645c382be37a22d7c3770196076a227c409089e18ec345863101e6106c221805307320ee420145ab853633f22cccf690b1319241e6456d8c7a03da25ec47502e212f200ac015001e13022adc617086a10dc33286e90c39155e18b81a487f70d4c1fd855c8aa716a466f4227844e19aa2a8cc8d190109861b38f1703a9097e1b48e2880d3097c130834a80c701a4031801a805701e4015800a8a83324c29bc33103950f1e02583c6890f171c24385e08a6310b41028bb2895711a428184aa8a571424593400b8016325a261c00b1fb913060058b4685d7002c17544b3801639e20f8c00b03e1129e0058f9a892b002c659449380163a2223cc00b1d2910f60058ea08873002c7a8426f801609ba214c00b1ef110860058b9e868b002c1a2441d801632921f6c00b1c810fae0058da487b7002c2c4434380161662195c00b0b550b960058e0a827f002c09f42c38016383a15fc00b198d0af60058dc68457002c6e4419780161b5a07ec00b0a61006e005801a80df03f47584051862a0792004c00907da065a00bc67500230c147ac4009954a) (q (ReplayFast.packedGroup 6 0x1cbe2dd86bd0cea1cc439783f312b21cee18681bc8e5f0fcc40d4705869e0da428387050e5e1cde18885388e5f0fcc40c4705869e0da422c85bb0d021af4151867501f6206a015c9f70e5e32141af802b014a3bcc0e280310db21c12015c72f005519ee01f81dc80571cc4642802b0e0a19ec1f989608cf7321439b87330cf51cde1f9895e808f0cec02381968cf7115433d846517ce0e6c39ac3f312b91cce265858518122f3c15b822317851cc628a8377192605540b882c28e5f00ac28a8c851c6e1ad4320882f13da279c4e0812306120dbc0c3815702aa07741bb80b50dfa259a266c4cd1d851c8e70083611c0605b428a86a70dc2329c32d84e50126006c0258f111c51085e6428723042e23b447a890108b22364348c3690a0e0d3c1558ce6842f1c8c64282f300f21a442f182ab042e26dc15583e50dde1bc433486750b7638b44c34217861e085a396c46d09f61a2a395c01b099e3b0c2fc80628e53115c28b416982d2006a393c44d0fd51c961b880c10df906960b4812b03491c8e779872280c7133400d80631bc11c8e09c8c550cb6024c00d816f0aaf133c2ab472186e61bf2015c35f09fa131c1f6802b07051c7e049807f09ce0fb21e7c093079d1c7614f87b48e370d7c6d842818fea141c30f86ed0de2196433a871b0f6a1f0410485a905011c6e1a790088e331ee43f086fd0fb501e626786a71c0605b477a84bd1a32012c272801b00f20fb2348c9f7190a279c34889668e0b264c3488948801f003c001815083770c4408f81ba8c5b18ec7034115822a0a322a7c0a5003504ce238813281cf039c38c87f086371af400bc34f002d0bce1bb824706be1a9c01a841d058609bc77d8c92806b059c095803481cf285407389430fe227c43828a16857f0d8c67340ed86ae0702073ca1501da1fc44f8871b057e23ec50b82f30b7628142e588b10a9e039a179c5090d621af464686e50cea32046e8831b05e6274a15fc4550a0a285c1b4862d140a3b5467388b1069e0afc4d843e7816e3234358850907cd1c6e4bf8a150fe20fcc50b462d990a22c41a985050c5a339a20dc39b08351a9e1af8f868c5318a43534649879a1924793423d8a3a313c62286b7047a2e6238cc2ab13e118b61b189d284fb015c13e431f863e18b2000c31f00011a9e18f86a68d830c7c3604629863e18a238bc377036616841ad82470b3e35ac73e855501520a2c5d285e88e2b01d459c40ed81da2852388c3a509a20fe2274c24706be0ddc0d9859f1cfa398c14582930bd2033c06684e91749124e1618f4081db03b43f8871113e220fc50b83f312fe11541bb83690e26250c12385cb140a16ec77586bd0b4a19d465c829301f6012406689b11cc6124c274c4e9079d1c4e15483ee8e2327c445887f1142e0d4c387c45505561a02386c2af1b551a46222869108ed03b60768a148e173b0407d4709861a39da383c2a90e0b11541f74703861a274a076c8fb0fe2285c4f88509107e1c144a1870301da1ac46468e3113a51c164f8883f06a21c0e08789d281db0d4c4588c8507ce281206fc0e70a9e037c0768fa68e031b9477246fd8b5211346cc417b862e3aba08ac11502f51bee1b4835108ee0a6c644417b809a05ea37cc44d0b523baa37bc0890dc71a8c6e542f586ea185c0d78c8d0dca0bd4331413382663ce21c5cc8d0dca0e2a2f6c4fb072e0eb4371431f863e1db221ec6b11b950e3e269843c871b1774797431f8ece141c18f838f071a185c0d68c22894f17bc2f680fc867f118408342bd86a6059428681d483870d94253414588be3d82015c1c3028a0cfc01582bd009610e237ac51504b6078a379c3a507f1029e04a80a700351b5e1d2845f200a10aa305c1c906623802243c1c91bca0ccc1988099011a1b5a241c415014213fc7bd812b09050e8e03c81a31d96008c00d43378272315432d839302de017c0d142398472380c09b812b0da901f6228851c80f71454169846d09fa06c403e8c910706125c0e385d906620cdc1d4848702aa01ec12d407d8a2a11b40998145067e01f412d801b078210e219fc51508da13f40d881dd1926150412d833f1a890e2e3058620864f0d7c6d4423982da3804701823906720cc406383831f320e4a18fc3270eda1d9c28387490e020c7c186873a8713118408243278e921db43b385070c2e1c2c193875f07120e2c18f871506063b821c4c507023604ec3ac8389071e0e8c28d46e782da133c09c85568dc311d40b881311835105e08d84168dbf141422146d79b3a1b5413781da8a6f1b5429b4327864e1d9a241c1cb06621b540ed854102d6120c13746d5818e030c00d43278eda185c19385e70e751a7e09d81c91ef61a7a368c2a91f8d1a9615483671d823c6234fcde5066602546ce826f00360cc426a8ecb03b510761bb82c303b50e2e1c7838d035e308a193c503071e0e2c7ca841d0c5e0c9c6ef431f871e0e3428d869f0d620c8418f86968d3f0e3c1c68539064e0ca4611448389da0fd220ec38f0716107213dc41b04f6120a34dcdd90c1710ec70b45ff827e006c1d684968b930c0c6ab458b9a3212ec2f782ec883b107434f457b86a60c446a38d9a8ad7058434d4563823602047b0454598fe03f2261c6a50835129e1518ed488f301ac0d1443d80d6069a21cc5151b590c4e02a831303150f5e1eb860a85c7) (ReplayFast.packedGroup 6 0x54c28f86b70d7a18ec33a83d9034e014c15580f88e9f0b042df8319006d1cfe75d82688e5314540ee8c9302e205cc198833b192a18aa160c02b0e7e1ca4267814f171e180c3088c0517ba0b044ca887702422072394c73f0e9e00ac70087288e9f27dc1bb87468e7f00ac3a784cf029e2e3c30686030c220f446028bdd05821d6c3ac873f06ee1d2c1e987308eb3145464983770e7d1d3e01587291c060ef42c58475005605b479081530a3e1af433a83d91d62069a3a0c9db11263d6c4c8458b82da14542c54735876a31fa0e1c73503850b9e17389c28bf727a44ce867d11350f9e47789e907ce25a22bdc5070e81146628c857b0f861f643be87db0f22115c1fb457b9f7a15ec28387e50e9e0d4c3ac85fb0ef61e0418284570ee338941bf47598ef21f04186900e8e9f1e343b8878f06220d3c807457b8f0e1e642fd87c88a33131c2bd874f0eb2141c4ef834b0a3a1ac435a86e50c82187c2f18d8d02ae1e0c417851913351e0e43b88850ff60c247f04759906226741fb889a8af73ef43ac85070af6116c28e86b30d7a191433a87831da20d4c34082a312e91e0e40080fb110115ee655878308b23e7444e8833133e0a8c2bd47838a0e147434086b30546191440b88691b36252a3accfbd0eb21d6c3a9837f0eab0d4c45a47538ce619a428f47499da223d23a0c51d0696389a1ecc3030379085e10b890087a72fd460083d307b22f9c0148b368e53053c5c88bff08b60f421d4c3a908051546284851d05ce1ac42a887ca87ab1ca43a083d307a91d065fc83df16691ca65f28beb07b22cca391c1b51e35070e4f0897113fa070c451471b8696187a315c755012e006a21ec62b0f2a1e0c08f87c485e331341788c68836f11343f4403184d609a4018819681af14246f9407b81021aaa015c02b0fea035c03d802b190a10f40db871a8e3b1fa43f2845702211c6e28387e90f461f1c3f2834f0e521f5438cc3690d621af471c8e5e836f10f41b4850701ae01ec0158c850fd21f9439486bd04be19d42f18079036d10f601587de822311945ff40d78056321403d8f0f01ae10f4088870588ca052e3f687e90fca0e6c0a545838f0a1e8c80087d4897b0a043d1443d80f6321478780d700561f743ec87db0736115c2328be682231194088414b88ae31ba088c4cf0f0a1fb43f487e50faa0e6c22b830d0c22319203dc02b0fea00ac642811100f61f7c1b487e90f8e0d3c0a583cf861e0dfa140c2030f7d052e28381de80f7141c03d84cb005632140a582811d861c1427284e30fd21e8c723843c8503141c2f183e50dde19a410fcdcb0fd1052e03d84cb005632141e785e31d861c143b781570b05044603d8c85005638041798e030d4e1c8c03c833b06c202d42f187191e6e1c6c1f2828101261bc438e80630cea0d3c590407b80561fd40888f0f1c7e13f4265802b190a0d7c03d8d050706052c1e084bd097e055c2c187850f461f1c10f87d483bf077c6e545838f3e1f6c3e5844d05cd12f678785e3097901ee08884cb00f5154e3ed834b0f7211342a944bd879e0da41f286f10cea06da1e7c5070fb61f2c1b78e271b9505462268780822300ac08887a50a361ac435e8c8d0cea1fd425e84cb0f42178c0a881571caa1e8a0a8c4bf0ede0f041e783ec822300ac3fa81510056141c3d0851b0bc61af433a8111097b1f7c1b481b78f0a03ec3e341118996160c088833b0e3e3bcc12d41118996160c3a984bd06be04440e684e7036e07dc1364583897a14541af81e3097e37b43b7833b0782153c0e6807f0685054601585830fea132c1af87a10bc612f43da8753038a05443a087488b0700ac2c185e30f421fd23dbc3630e85160e370851509960d7c77980470f6a1d4c0ec858303891ed625f876f0096153c1f647a19c52097c1b787ca8ecf1d9c6f1470586be04e462a87048edf13946b8476d8b1e03f23b5c44d1f4d1da62d28db68ecf36e4756476383f23a6475147558eaa006a3b0c36901f507be20681ee8ebf0aac15089688ebb02ec4b4456d8ada147a06bc35f01ae00ca2c1c35f036213de132801d1b99103e1b4834b86e63f42136c26506823f3c1d941b782e6096c0cb807e82233be437081730ea60d7c0d881430686065c03f84f7081e0b5c1a582cf022209b41728d310c2a160c0db475381261d4a3adc75710560c14411473d9f7a211407d873d12a11d6622d845913f9160e2be858301f90b8e1bb82e28eaf0c34188898e8e93003c79b87488b1b16342cd432b88da0cac25383ab8756400a3aac19718691d4e052825a89eb13d480880088ea30c540de474f88b63eda3a6c4e700fd1d2e3288d5119711d266a581508e8f0fcc4b34745812605a239dc2ab1c5900461a7801082d305bc0b44705839a153e049854e842f34ec4fb402b805634ec4fb802b1a7600ac1ba8c851cd6323435885bb13cd00ae38282170056240464288f5101216ec35e86750e76238a39bc3690a0e1cbe1a787368e0b085c476802b80561c1439787451de626da3a2c731108a275c4c183cd061a0a8c7f747438a0a0c3429c472f86be1cbc39880a5038a1d0601886d88e5f3ef4422861d01f51c16015835f0e5e029477981c500621c1436c873e8e0b32141af86d90e091cbe397802a8e7f2084283851b0d7a19d44a7873d854631f44c6472f990a1cc439783f312e9))))) (q (q (q (ReplayFast.packedGroup 6 0x32e40fb87651d5209942de85b9052e00bc2b8840107aa3f1422687e2804b009406f802b029b131c26784cb0c22183401b8d13183212c432883d50efe1e4c02887e6806f133c2658074804b011c012803700620c5c62a8ef901520354315800d02de1cac2ab81a90012011402183791dea17bc2fa8a8f043207e416784b28063168418b8c5506b605b470185571f0604f400d80970061013e1bc82b7021a08c4167804f0bea3062027cef9009e13c466c8579096500de06f8037097a1fd201bc047004a168477c835b044a161422e842f07f210141d383c1077e03f4125826b07561ca2012c047004a0c5c0a68585006d053602380250bc2037c18b8c6b0e090096201802b008e0d6c17085f30bea17e41bc814d0422306403a80250bca0f0402087631b5a129c27184f1049613dc648414d85c217e42fa8403008e037c1ad802b0e3a09b41ec80251ea6000c020814d1a1a1e1c3bb82030ee50b86023847305c2161415b8391004a0f0402084be85c311b477c8075056e0ebc2bf85790c1e16cc07e823104960b84273834a88e700ac02380df0e3a16141ad826d097e0f6402080248807100c02385f50bf20adc60c842f8a2a00940b9867a8807089428a8047080611b402784b9197e161466c80250219100e112804706b600ac2c2826d097e05cc01283d9880a100c2de8d7b04d200bc681426d8b0a011c1e08cbf004a2f0c6048229167100961ad806d1dda1b74012826c875f33647d6821a844b01d415b8b39178608941148bdf0c1e3022176c16d097e37b43b78d190b42315405482ed08ba3b0c21783ab0c550bb623985a118aa0bb429283c3076a18ac06980971d710bb618b82ed075e33bc19c8eb281530d6c0fb80a9027a09b21d7c5a101fa333c2cd80030b6e1cd21d5c09701a500ce1d7854b00650d2e2dc85790ed90b8e2ef83aa809f11b425c804f1a4107662d090030b3635ac07e84230af2170206ec5150366131c2ee846d1e5e34fc27d90030d520024244858d01b9037e171834b03b2011c06f85a107b235aa06fc0df079a1acc3228748896b0da41b188e487b302043428c74869707641e686b30c8a31d404082e3048e011c1ad8e130e610b8e0ec83cd0d7a19d41a98fbd04c70aac1c041d980560d2c131804700561c5c0ec4263805634ec42880471df200ac1e686b30d0e0d6c0ec824706ee167c14582930e623aa40fb85910db2020471188a683b322d41f98870808f098c3ef8263008e0f6417181d90a0a372c28e8449098a1fa42d08f2f074a13ec2ec85d51be21512221c5050812113422144399eb61914336832a87b300ac023826305c61e5c3fa858507b21acc3228f5b0fd90f661b485051b96147422487ed1eb61fa432186e51dc6188217fc0c11f4d0b8e3e38263808e00ac171826307b20bfc44c83cd0d621acc64686450cfa3a5c08d8f3b11ce3c9c4dd42ff808e0f64262846d04c60b8c015850505fe0f3435886b30dca191433e8e971b36046c79d882d1a32178c4dd8dd30bf50f66171826305fe0f34359864506433d6c4f642ff80560b8c44c426385c6266a042c1ad0a0a0bfc04284091dfa0c8413186aa87a30a8c2b042e388aa0b8a1a5cd3b10a10b8e171804700560d2c1e686b30d7a191433a8ed11906004408d83d11e7627221e8c3cd0d66191434880f2869700ac171869111690b8e01582e31102037c46c42e385c60f3435986451906046c76886b10dca145402384cb00560d2c0b683d108da348c79c85e307ca26aa1e8c3cd0d66191476889a901e60da466f85a50b0a3aaa1a5c3cd0d7a19d41a9898d03a22082171c02b1101011e02387df008e0b8c22887e486570c3c70842e3808e1f1c282851d03b31af433a80110fa9011e22a802b008e08b40ec8d3b0a0e147435e867510a20b062ae88d9060a238a116c14f13ed076669d8900829f1664476404788aa011a06ec40d04b602be263814f1b19011e015804708da14540d984c7015e011c26380dd08da14540d981d906ee324c3a584b9058211944ef85f500b90376023846d0a2a06cc01584c7045a02be0b6858b1a3210e42f78d8f199e003400182c108ca02bc06e422d88da131c28a81b303b20ddc649874b09720b9411682c189f616340a7422d88ca17e42fa8bdd0b821d6c2d28eea83b300ac263846d0a2a06cc004851909f6163427c840d1cea0cc419d814f1b1a096c1d680a91efa125a0a7c4c70bde0caa079c9b714263d6c45a40538a0e401a023c455058211942d0851500560b8c267805313be011c12383770e62324c054874b00ea09a4258814e808f147c35b863b08ca00240234053899e11942d0851500a6091c1bb8731192602a43a5807504d212c4079814f87aa15e42da8e8481e7053c1e88a0117262e245c58b5d0a763baa029c51f0d7a19d4267873d05561a0411683531101011e2d085150366183439480b51e6e3c8402381d902aa0cc4133826b0962020420f842501e612bc02983d483b33c8428a84b503b233dc75283d5096209a2171c02b058211943a783d913ee141c28e86b10dca0b8c2d0872308ea1cfc04b80a90036141c0b6834b0c3e178c25f804b1c050b8e0b685a10a2a0ddc677858b19c21cfc05482e287b305b42d0851500121c8c1ec873e8e4705b428a8d19097617bc2fc8d8f199e3e440d343d98102107c05484250e46) (q (ReplayFast.packedGroup 6 0xebe1b384b4874f0094073439f8a1e156a0eac36703a90d2e286854c85ff0d941b4836711a109b622889fa80570bfc01582cf12e900ae01582ff11e900ae17f839f069600ac012826c873f0bfc1a5839f0a0a20dc1d781430e5e0e9a1d7c505075e25d450585a90b9a0c344e443af86a6229a1d5c4550e4d09b622a87bd04da1c9a1d3c94d01de26aa1cfc36506d225da1cec3530a71092e186824a871b113422889d886f340044e0434b80560cf622689e685ff113401542f1811224c2176c5590c2e1a1c0d78409017a169c33285c50bd6084436d8dbf0b261b02173c311069e1732167c203141508f61a98c8303063842108c39f073a18a2015c02b0422142411e851d0d62323440d8e3112b108f610882ff0055084610888cf00560844404838504531af433a82b68057084401588151196142428e86b1191a33ac4a9422399d62702045c637011500ae10885050a3a1ac4646802b044633ac476422399d22372015c80706e200aa108c22312ea141428e86b10dca0842111c223059e0bb4114881b0a0a372c35e867505e108a611e83650452050c173423d84520d9411e42f1921625640e8c35103a10bb611182cf004a050c7de82ed10361d4c07d894e85db050c11e82e78a0a1be46e586bd0cea03ec4db42cf859e206c43885051b961af433a89830aba0c344ac42cf859e0d9428286f91b961af433a88b506a60b861bf830d13ad0b3e37c8844856f0a7c727426d8df60fcc3d742298a0a1be46e586bd0cea096c3d982a30451096e1b2829b1e31092e1a98f588447088c4fb423d8a2a050c4148821108a0c141a782af0dfa11dc05a86eb0de20774330867502ae368467e423186a216aa111c507045a259a0a1c5150dc2050c04c808d0daa096c0ee41438a2a1b840a1853704b61b54111422d9f5611da0a1c35d02860712114c81318fa249a112c44d0fb5088e649833b0e9a150210ec2a30552242a108c477141507e607580331a2907662fc8611097d05360a6839083870efc2be817b8bde15ca0a7ccd51c86099a072cb8501ca2d220a6c6dd19f1044627186ca81fb306465f840481bf0d0408c819681bb0f5c6148c41043a317a054cc091786088c5e7409788ca2c92042c26b0a920992023c01b0a9e01fa01bc2490e3d00ce1ab8898806310243558cb7083100ae06080d6804b00c4023859f006611b477c85dd098e0a2c0ec8047006600c4012802b006e013e11687de806f131c123851506ee324c39882251d5100ce01287df004a011c01880330e2e16842aa824701be35ac2cf8ef90516166c74680fd067a15e475585c1076a109420f804f006e12bc1ea89de809f00cc01880470b3e3be4145859b01fa15e47558455094e16846b58097048e322c06f841104a209b40b48e4d1e5a12fa019c031048e011c2cf835b1dfe00ac0128ef90516115402784cb00b235ac75485e505260a441bb848f197a379c2f784bf0a3a055c35886b3191a19143438033109a23a404288e680b316f46f88296809f009422a80470062091c2cf835b1dfe00ac004846513be147c35886b30c8a1a1c114804f17fe2f9c2678611049608c471c8bdc809f11942cf8ef90516091c1bb8ba5052617a43a58ea90b720f4a019ce5505cd00c60128047009e00c401987e10e5a154a019c04f008e00c40a084c9004a0d6c39685dd068e0c5c0bd85e108aa3a2c7fb83410b0a178c17284a70422163c2db80dc8063013c0128047099e00cc02c87b90fc2080c018879e80b3011c02780330152133c18b802500b2161422e82b7029a178c088414d899e31541768ec301aa18aa088c45501bb15ec4b4875d13861d7c2828209047901660198047009e133c01282cf00b20bb40a6405988b6147c35886e50bc6016406e85070e3503763ae875f0ad900ce01281110056013c267802501ba0f9c019858505c1037622a85070a3a1ac435986450d0e0fcc0fc4033809e05b4023802508aa133c18b803308ca31bc5d4824b056e0bc2027c0dd008e070c012804f0223154c3f040dd808e070c088804f88da177426380dd071a34fc35482e301aa002409a862b00ea013a088c1c308aa131c0888025008e070c01584c70b0a0b840a784c7085e0adc1c842e193d23f4c3ae8505079a113c35b41c3804a070c3ef414d81aa05345bc422993de226c04289e883f32584433808512bd070e012804703860b84265858508ba115460081f9085e0adc59b822917810b860e185a10822009412882cf08b609b4308860d006e30646898059197e12c423d42cf92ba0fcc4f0426d97fe302c2db85bf181a302429a86cd0d9238f402c871483871154399802b004a011c019846503862ffc5f3860d18020f7c03a8b3683f303540fc424b937a26ec1cd89b8846323a442688070abe239a0fccb77029b02e405d88ca82970ffc014840481bf0d6c6564025804a011c2cf802b01be3be4145814b0b421c5c2cd8d6b0f4a03f404085790da6112428e86b30c8a31d43cb414b81be00ac0a680df03f2011c77c80250b3e091c1ad8231062e092c17285bd0b720a5c66c8eff1be2052a125c047004a167c77c828b048e00ac06f8d6b1d521794148848f1a4e32f42f785c11dea11240ab85510f4508c60fc80df0b0508961ad81f7198234bc13241f98056011c012859f1df20a2c12380df06b614541bb87311926) (ReplayFast.packedGroup 6 0x151a2a8c13f0345153612385948a97091c29d4537813e1b5429b816b008d071e09b81c68a93091c65882651ece04022a2c61708d21a547c0454386d21afa2a0c16d099e06a2106c70104190f661a983d88a770ddc20f453580be006a0f4c12d027a006a0f3c1e703d2198a225c2450536327a20dc4090896106a0cfc1ad1b2211a40cf452f861e1fe2296c2ab1db114661b2829f1db10f1e1858828878b0f1c1e2450d833e3d6a27cc35d1c9604c41c981ca84ab35f412a43d99eb60c3c6a342fd8bce0bf2192c14307b10bd6192827905e9104e1b28305055e104c118442985360c14157842889ef3b246e843c7878e15a4328829089eb0a7c1c044f1907e13164228e67105112fe1548fee89630dbc2f38e2884bf00ec50584b100760004502825f0bce272225ac24d003512c601d89e687b30d7c04f84b085db0f9c044402b805623b2146c5090a5a372a0e8c0c11f41022e00889d680770bb401d84590966147a01dc28d01160bb400083d90076285c281851b0d621ad435e8c8d0c8219d45ad84b5097e13143d981d10fad13161bb80cb03b6324c0ab84e31c96046c18a8186897f231c0e888e4896b140c28d86bd0cea3ef425e830d096912f6493825b12b512d628184890a7100ee01d844186a20d3c48e43d988821fd41af809f07b212c677986ad038a138c09886d5091911062588757088112c61b083631f7a0ebc3eb8247083d110650b85030a720d3c4db4425870e1eca15bc8c704b62342146c08b05da0a3422c851f0d66191476888b4851b022c45a808b05da00041468a170a06146c359864501161092146ca170a06146c35886bd191a197c33a8b5b02b60adc3cc885310e62244123837701960c341b18161051a3d641038dd6856f0d4c15b82e186c6275a15bc51b0d7a19d4170415b8a06056a114c35b048e14bc2a1415b8452146a045c2ed096a12f471b84a705da12f471b86bd0cea0da415b84b102b614f471b86b10d3a097c2f383691b6e022c283861711760b4c49184690df2240c06585af02ae10242558c230882293a0adce370d7a19d4075815a897b0adc17680010a0e077c4a183510e06082a15bc4b105da000425e825f0bce1f5412f85e701160adc37c895909d2238a15bce370d7a19d41b48db70b4a022c15b83150aba21c407f8850897b141c37c81df097a274c4bf900109d223ea25ec7030aba22c225ac5bb09671af433a875089630bb400084b11c6e1af433a876104be179c4c6405180a22202258c44d0a0e147435e86750ec226c2257c6b10dca364c4e044a78d621b946c987d487b30f64480448d83ba3884080442f889a179c13b441f81963ca42d743859b2611dc43242ed800238144f8851b0d621b944e08d9313ed0afe04588ec844739f414542119162060e281851b116a1ac43728d93111d022e1ba85c280570dc42e14001800220dc000802b004a022c0c1821104461fac49d82a9047b1414672422384460c343e787071241088e283853884230da41b189ca805700ac00980011392400447a417786ce1c220b1c66b191a3afa0acc3530a120d9c28d853902ee37a2045c9e70003022c000841f0002022c0ac816306a21414108878710560aa415f42118e261e120b1c001004a022c4084159905e022e226808b02b2058c1a8803a82c70564000842e82b30564045871302b2022c00085bb0d7a19d4012873b124905660458001004a3e5c3fa85070a3a1af433a815a81171134000808b13ee141c28e87df0c5a1ada045c025125d0006000851505b600aa01dc5051b96275c35e8363061a397a018c31b1b950006018880900620004012841f0a12147441786bd0cea1e141ca8810800300c44228031089a00ac284851d000220bc408882906a21c62000c5090a3a0dd406b86b1191a395401d808b03721acc34380db04a212342c886ff1052058c000408b905e20a440083530e3100c601881590422022c1c2421182b200c401286b70c761e8c22c8e07118908363728c8d1caa18f40ab8ec4811711642fb4085870a11643d140318062089202cc20d052100c60458159047a00ac22686bd0cea0ebc07d803111c60c347ea8f5880631acc343835f048e027c658808511b23c3c77c8e63006223e41db839b11e6132c02c415b862a082a045c15911d9007e06280c90035000605e8e231b7e007c000808a82b308f401582230a12372c28486b1191a33ac4eb86b1191a32040ac815b06ce1af433a80fb0a12075c67586b30d0e1b940d784a10c2e37646cb85590812113405e85a70d2e17142f586db0c4a1ce44c682ed04220d740188924844714241118dca89130d444a34297852e1232111c5090d623234111423d847a089435e88ed0cea0ebc244837f06a62142244c30d11c508f62848dcb0a121ac435986bd191a191433a8ceb1382320411e888e88f70d4442342f185e2226a239c44d0a55116e800888e84ff14246e54023820e042401180b284130dac104827e889f02d4390442f804a251a212c089128d107e22c815086e70dcc30b8f8c8833146c35185b088070dcc07743f988ee1fd21f3c5050dc50f7e23b890087b3211480089d683f7177c0a481fa844b14146e5418386a224e20bbc18302ed065e22a8224808f065c02342bd86da0af21ebc4fb0dad01a62a4806887a713bc27a425d86820972019c34f0065))) (q (ReplayFast.packedGroup 6 0x1dec1a8900e80b71ad432081870316058402d87cc8b030334067820105d515ce08881e284470ddc0d982470b3e0d6c11180fe896b12d410940598b5a016229bc3411aed054622a81508a5716fc2db83b10522010c036422f845e3002294c1f119e504563678cf306820452215c24706b6384a014c029085514661268c34899711b466144b786ee1b846f782c31e821bd2255c5290a4a17c224dc4550f0910d67df82e8869713ac0a483ad0939056e47184b1120100ae01d84a104420294015815b06ca20240bc88291cb20594325864d191a18bc335834b05a620041a98518869706bc281883b08d212ac295843514fa1992167c0a51011056e417802b80760884052815b00550a7612f883e83ef315409c865b011a02641c9816900be0682042c7a3118a37ec428403b844202940fb808513e20a7447d803b062e0a7c4e980c106162e0a01dc03b107d0a760fb8a05010b07dc11080a509360b3c1a58001010a0d94124829d06a613d214ec6f910a5021619b8025053a3e7c33986690109126e167828d11d90b3e16788f488f7080c4544473862e17742f081410b0a01ac231838f1d1612dc7f64299848a0a646ea43df8406284a0fbc22103a202940fb88fa856f11840518189023107de05281f70b4e046c78788ed0a0a146c3598645190621420fbc0a503ee0882124c66b0dca0f7a0fbc8ed08f611cc23085050a361ac435e86e50cea0adc1ad8da301460464124810b03ee041a23dc1fd08f50ade23b82b688f723b4012879d1f3e19cc334820e88e70d94012879d0b56214220ccce50d7611ea1a5c0c10ed50986497882f13da106444c42218242253a0c4c06b04410486130834b12ce048405288cf130638d443883530311105e2c28582869702941a588cf12ce21c420b890a83130d9c28489590e3214740c4866b06162d6220bc3670a120e2e15286ba8697098409080a50866233c4b3897506ce0cdc4bf895902ca11ca19bc4cf066d098605288cf0f7e34ec4b341898a120e2a090c94f014a206c4b388cf12b2097c0ae830d0ca6192c32686450c8209844388353037e046c09085dd0b4e39444bf817912de0d2c5d08b9b03120f843098ba284c3233c4b389590ca63234335830d02ba0d9c284825f06ba32144858e3b04c2105c3df42779b26179c375862f04ed029624d80a512cd0036006800300be031c059444f889e380a0a5c4cb0295086610c8c2d1831139e0f88f12895316045d8439f88a2224a13bc1ad08d209dc1cf84a8895f12bc28b449b814a100c4fb40ef9b262092052c0ef014a253a1c2c3270d5a1a9c09584e70a6d0dfe06380c31b3a04fc2f686d483d326a401d882081df029407789b68233028c2d08fd9051d02960f480a502320dfc4bf898307c625621bfc4b3000104660f480a506fe12cc08c81fd10de21cc1c286eb0c5e07f443285e70a0a037c230849b10da11a46ca84a910d20ee40358eda82330c5c1a980df08c2083c35986450382320c040811b020e042c06180c700ca006c0f8826f1e2604641988eee86ff02940f4837f03fa21c21bfc1e906fd04864bd812110350dfe7de8353041e1af433a837e822f31ec09a81171a7d0dfe1bf8959061a206a192c6fb10c108f62288c7283d308f405281e9064a0e8445a8365053e16aa192c0df07420c9437c88a6864b0d4c1b285b108ed037e051835b0b42037a0f4c23d014a07a42b985c304be0c9440145c3990a22d22dcc25f108915ce0f483650ae5166e23a86d48ae70d4c422874313ad07a611e80a503d2097c37c883683d30d9405185a108c207a4083810b018e01cc2c287690da512ce2678572847b0294259823d0743329c32d8099011a0e822b9c573027a166a2d5c5050d75166e2b9816d00ca068a259c0a5047a0d74180825f0966097c37d8844847b03ac11e44b3901a1be4409423d847a251c077c36501dd08f614d8365047912b679080b087f3179c6c986a10959077645a894701061fd2052c4b303ba253c3df83f9062e02941d3887113060aac1b483530b850fe63df890b13060aa41b48f190cda19cc3228669010616ec438843312e907760ee859b0f8d07760ee84b307f20c5c05283a706ca1fd43cb83530b560f942d8c6f10cea13d22d5c5e70fa9077625983f9062e02942d583a6814b04e432d8e4b014a024c271826f03ba3d540d045ab8546140c1b283f30d7622d21fcc5ab07f20a6c3d843f986ca3e5c1c0866b0dca0fe22d5c5b11a2a16aa2d8c4b307e6122415183650b6216e437380e70b87140c67245b981d60f44336864500dd16c621980eb0b5718741e845a78bba3c92259c4b30f0a206c1f98844896712cc3df87d50fea12c41d386fb0f6112ce25983cc8b370fcc4db459582ae3f822c9c2270461163e23080a30b421b1414740b38212040423080b28b1b118405081068b17118c7a4458388c63faa2bec4fb0bfd14c62308d1083ff2ecc0ff85308af70ccc08c426b9f262d4a0fbc06101b107a604d8e6881bf09a413581f706760924137815503b613ac06381e901bd15ce7018c550da90e8613784e509c605540ee8339018e1b541d081188ae3338c5f4454786aa09142a3448b861e122a2b6ccfb016604fc7664569818a38222b0cf0b0ab9157e12986628ab7162c701455986820acc1ed4555985e17f46668b448aa716a431145478b52) (q (ReplayFast.packedGroup 6 0x14f4005404d86f200a2020c51b0d6619146fe8edd0fbe020419f4029800623b446283510f6e238a011c24d018a1034048807e803b117c676400b924a40044084003857200ac001800b0046088c00081b306b6091c2ee8377013a0334067801d05aa09940148e3f05d500a668081490d9e00bc0aa84eb0a41007606780cd003a38fc260401d86b6091c7f28e130039008e15c802b0e2e002a00ec35b048e0ddc0d9809d019a033c161849518f60074773400b8006002c15c802b06ee010406582d301ba140c01480670892093416980cb0045010600080e70a06097c0a8806080170ae4015800309f617741bb81b300160104065807701c6013463d81e3096a13ac27780590c22126417182cd05ae0d142fc8aea809b06cc1bb85dd019601dc071846100d20b4c7948e711f5e388405940418016000c15c802b0bba0ddc020804d0586184408b404d89f60eb40a4868d093a1b3c7774041857200ac1bb81db057200ac00185dd001601041bb8c3700b6045c25a804d0219016e308800a808313ec1d681490d1a016a005c2b90056000c27d85dd06ee002c065806d03c613ac0208fb91d320a4c31c85b30761010615c802b0006002c06583770bba01040368c7b096a01640f184eb08c202a42ce82570ab23dca054c4ed02222e1c76f406d857200ac001800b06ee1774065804100ee3ca419a853f056212d4654804d1831002e27d85dd06ee002c0a38def04ba0d0c1748f29187a02a2005c4fb0bba0ddc074800b18f605541a5841c801713ec1bb86cf1ce201b40568341066a3a647898f0d187a002c7a6843081d3131c265873081cb36ec359406989f60b2c16c8069187a067424e40e389f60eb40a486cf01533d0c24e404189f60eb40a481fb0b62010424e846f07b501de26384cb02e101b627382c308e204d421a4041875a05247918f4a80070ae401580030a7601b2014c2130c72019c67d863280070ae4015806d0196000c00083770052076c16d84e309f2010402681090522118c2da84d9015100a6001825f057200ac03682230a0a037401483030a361ac435e86e50cea061c1a480ee80cf097c28e86b10dca01dc0c34029800601b415c802b049e088c06e8029066a0d042d88cf30b5d00a615c802b0446032c2ed85d70052019c2d1828b0af23caa06ec0010539027612384e680db000c12f815100d901de281851d0d7a19d435886e501de0a9471683ef105501b600182b90056097c036881109d20794400406d84be16e43c28713105d018628e86b100c21af2033c503057200ac12f83770bb6175c145851d05261ac435e824700c31b9433a818701de0d442dc83c70415016e1bb86cf03b5010e6648d42807b124460c40298bb6175c1a2828b0031000e00181fd057200ac065871706ee00f401480430c0a18e41a0833502e635942d74043808601cc78f8fc11e01010e230809d020d00a601e800308c20ae401580cb06ee1614033806102e200a431c84b50c22010c14885c109220ffc213810680870ae401586050c2216b425483450bf20ad2014c2b90056000c01e81fd08c2032c38b837700520ae40158003007a010c033817100c216140fe846101961c5c1bb85cf0bb6175c100828b052200642b48491066a0ecc1ff852902360e640f185010a36098435980eb0c8a1a640df84851159010e0fe846101961c5c1bb8603005300a431c403d857200ac00180cb08c20422014c341066a3a642c18f0d187a15ca010c4550fa9000e001835d057200ac38b80210afe15e430785b30c021abc7484021857200ac00184b71bde008418186110c0a17e40218029057200ac25b80e70e2e00f400483c500da01dc11e805a80db37bc1ae87170b020a242ce85c0807b10142038cbd187a2d0a014c2b9005612dc22e83c50892039c6f784ff06ba1c5c28f86b10d6a1af437286410cea00a402d8b51187a108c1da80dd007a1494741405b8f9a12c43f3403d839a058408d805a805337bc27f82b9037a00a4077842300aa062c5a88b5516ae00f45a7404386ee01d4737806d1e1211740f1805900860a4427584a91d260a2a03bcb4d01ca03a2014c35d039a038c09882c280430ae40158003096e37bc38b83430052306465e802108ba1364295402986ba3bc2010cd13187a100426c83b080070ae4015871706ee000c2bc860f0b66180429f8e8480070ae40158717029600a415c802b06ee0e4400180210c223bdc292820100ed00861c881151a2635b47414003872232f41bb81b300061b3c24781db02aa14942b7828709de08dc010402986ee01d47a98f1d1cde11740aa841d09c613b4014414b857200ac28a81e106ee05543988ef90a32053465e848f1aba0f4c292823b00ea11740a5423b857200ac1bb851502aa07840a68d5d0042324c1438717036608de11b861105aa01da11bc2b91a2630f474783d505a2169c11b85ab165108de11b823b17c114662bf85790b660d14742428986ee06cc06680cf05121252273c3771e52076a08ac3771926076c28a8f29066a04520b9c02716c505c606583771e0e05cc0b886f5072e14621a1c35d019a033c1a184e68a7f0d0419a853e8b630d0419a8f1483cb20bc42283c703c914fe29f8e908b572cec59e803d1665169e5ea8bcb1d4e2e222c1cf1519e5061e4058d93102503be077883082c3038c3be87870eea) (ReplayFast.packedGroup 6 0x251c059c0b3045904d64868907085e240a06ec031015a029411c80dd026a274c1828231044e285a09ac0ad047225fa06ec0ad014a141424180dd026a04464e4844d022104d614d834f060a04b411881df1415044611689d681bb02b42418959130610bc4ba40ad85b616bc06584e309da05ac0b3839307ea071c00d40838022223a018c0ad0106037401880830fd903766fd893e810700c4056808301ba3d6c32286b3079a1f7a06ec0270f8637ec4884083815a00c404180dd024e0c3c1fd40dd86d2141c08880270f520da4283838a8107009c04180dd0c8a19b435983cd0849044622a82ab1ff103be1b4861706a606b435886b30d7a1b94322867507ca07042ae8f1905de157a06ec0270f9237ec48e40839eb61f24041891c815b02b401888b5026a2182056c3bd04210266282851b012b1af433a8386806300c404a80ad035a029406e80ef13de02644b040ef814a03bc09e8305022104f62838e0106c20e72077c1ad12fa25044e8829b152a104a06ec0a5035a03bc4f7896101ba24aa077c1ad01de283c4e6893d085225e2077c0ef021a044649186fb12a904366c98c87002103be4be894104b619ac372804c815b00c404a886d115e217437d8894812b00c401383bd00c216bc065850502ae02b404a80ef0212040422480810a3a1a8c07640ef931226bc4d689a506de179c2268ff2815b21f4457888b115601b615783071a0d00c6018806d014a3d6c32286b30cda03bc4b3892f015a27da077c0a5002238dc25e406d8062226445a832510e100c601885af02ce05ac1de850501960184013806d01de044408681390dc63d6a09cc0270dee2462088c10d140e269c4e381270ccd043671786b30c8a3f6c08040318b5e059c0b583bd0a0a032c030802700da04340888897111a00c445241358f2e37fc4384131853604b61828542822f113450540ef822e04b42838135004e04c40d680ef027224b422789048273103c28381ad1b22190c32386e50c3e189c2f185070c2e258c270846705ed03be4dd892901de257a09ac02702620ef44f2892d0dc63642098c0a5077a265a096c117004e27a44f98931133a380c70083bd1b22270c05a836112d2190c32b8298822f27dc0968027022e185c28181310a0608b4281844d04ee26ea098c95f033e2412096c027022e185c28185af02ae0fe44dd819f123d045e28182771309045642d844f10bd044628281090202112423180810a2e1ac435986e50d0e04446c988890836221a088c8a90836228a086c87b014a220c1de887f085e21d2077c3730c35038e22a87968133026430d40ad835a02b405240dd93d6151c4de40ad88ee1ba41b989c0813324ac1b989bc812b01842d780cb02d6059c036c3970711009e15c8027014a01b404a803b024238bc35e867504b623b204ac06d0572009c05288c480db0ae401381d10241010635e86750a79009e013800300820254036833711fa146c35886e511c624046c988fa80db009c04a8099015a01b41e687a280db1af433a806d0f4502b601380951189026601388ed012b000c020813906ba025432d808d01320c5c19b809d06ce02b402f81f11e8d02b67e481a0812b037404a80e701c602b206ec09501ba039a071c0e306a2142428d8d0f0552129c3eb40e386ce038a06ec9c106da038a04ac003008203bc04a80dd0fa90256267831718aa04e41ae809481bb03bc05680dd06a214243fa8719043d03be02080ad01ba000c09c83950cd6323464081570aad03763ef8df506ea0db44e140ad81ba039c05680e986ce2494071c1651bd1037600180410272315418b80ad099e0d7406e80959bde13fc78981cd06720d0404a80a702d23c040d340dd81ba038c13f893881c7083435840dd89121ecc49d8ff10b8d02b603387ac8083009c02088c5008221844978db5015a251a059c44d127102b6284851b0e322492020c041004e23b448082a50a0e0da420c4041808222641a880a880830d6405485090a361acc32280890d6232344f389f71c2e02d402040a9854a343a04ec5090a361ac46468fb4812319ac29e407f8b32218a03bcd3b0b32226a036c2a9075e3c62034cdfb1109019e324891e80b305940ea40278006009c03083170b5e05ac0b38377019601640d5813d09690166001802700c20c5c2d7837701960644794833500b101862d7816b02ce032c1bb80650969016679485370201009e1bb8003004e10cc32d8139194e138c64980b11a3600b418b8fd70356181c689402780060164034806106ee380418b8067004d01a6096813d031a1072033c003062e016403086010bb61b0c5ef8c0904662ed2030c05900060ddc0ca81db0006066c26b83171cca180c174405980060ddc18b850500b206ac0d4812d027a05ac16184b480b3135c28d86b30c8a01643068d13183230f465e83d480b31f9422a8058804f0ba401382011abe12ac30a405983ba24d438989de809b273c6c98a1280170bc44f4400380b2002c15c802b0006091c1ad8da30002016c026405980b6002c012805880b7097c005835b057200ac12380031b460e9c012817900b6057c1bc8ba10c220c545cd405b80160ae4015824704be0d6c6d183a70006056a02cc003009b13c440440298e3201f2005c00b00062024408882f108a20a41a887191c6d002e014804d06ce142428d86bd0cea)))) (q (q (ReplayFast.packedGroup 6 0x20a018c005004e01a4086814b0062142428d86b30c8a0522018c8d30062191435984cf1c5e23aa0a5c10d1131052609f892b028f3d6c488413f81123fd44f18127132504360348115027e0d9c284810c827f14240138135027204f6013891a8273146c3598645011226a209ac027110104560028083022a04b600288508107009c46c4069804e020c23085050a361acc322812d00d22262096c877122203ae2c38edc819f33a4110408381d604b42848461019e04d435e8675010504d6284851a825b03ac0028851022b026446182151eb503ae08a850908c2033c08a802710aa02a607580a8822b0014013884908c214140674113822219ac1c34111991a1b9434d410d869e0c3c29c40cf8a361acc3228042816307d40ff406d90b211842988ffc80d3161c07640438b0e31d2018c84d1eb623a2016c387061e3f2c10588c6802f054c0da8112800b00c400b800501ce14540b68d230c16010c01684550bc6014c7f9836f00d2247a016c02d000a06dc0168031002e0014073851502da348c2f184c908da12ec1dc80430a0e380c05a8e01077a0d8430f86ed0c62111c2d484430f79010e002802d002e039c01883ab0c16010c28280cf10c5010e002801701ce00c430581151bf622d2016c031002e0014073802182da06cc27d846d0a2a02bc2cb840b0d71005e058802d002e0084088803103920ccc6ce83310276379426a804302ae0434036891e821b04344924111804e115448880530bce243a058c017005a11542818713095d00b600b8031004207241998d9d066204ec6f28005004e00b43d487ad09aa010c05887aa805b005c088802d004101c615783051a0d010e1d181da805b00c400281c90662379401387c70fbe010c077802d09d601c40aa80b1855e0c1430440439bca161426a81c9066a0cc4250812d095a346c0588043075104b60e48335069a0cc40ed812d1e521e9a016cde503920cc423280ef09d6324c058802d1ff903be26a813b09fa345c24b85d902e9005e0888503000a009c09a891d01de24c428e86bd002e249a09ac0210062044408a800503920d3428183ab13ee0aa41708ce6822b00143fa411180621a7c01040ef8f66116449d40cf804e1ecc49d891d0167108428e40218042115401080b3004e251c48d8691125d02ce01084550042009c05980cf0a0637e406ec899021a223a067c5031bf222d2059c5031bf22202010c021000a1ec2056c3550c2e0da41f78c21041500fe15283ee804300143ef8027000a1fd40fc803f000a009c3e3810d004101c622887cc807f1f7c281851d0d7a19d435986450d621b9430b836907de082c01f81ad1fea3b74129832f05761f1a01fcd930f1d001e0aa81db09d6033c066813f0afa068c79c800700e1008e70180c7018604fc0b684c908f200fa002c005124a008c00280b3138202b437d89588167275c002c02301660444002892f01ba141c09a8305027a250a06ec031090e217c00981150271001601180b30222141c09a836f0062135400281ad01de03744b383730dd2187c2f18f5713e103be0d6836f0a0e0c1409e842918da3914077808112e6147406580610c65001601884871132008c05981110a0e04d40188305000a164c09cc48710e104d60188487004e0294009887f0272269a088c94713ee00c40598135004e04440118363060a39145054111814a004c4d940b3804604440a381490a0602ca0a4c1471b261ba430b8031090e044413880a5055e0dac1aa8f75026206b444c4147928e00c40888023026a27dc2e98a0a826b121c45a41118222037409a8d930de219d40088966826b008c0188005014904464c180dd804602b6018800586ee0b6c2d780cb015a018427584e302d6059c26a81010ada001425a403589aa01ac3794023890600c426a8023014a03742308135022227dc4f88035138104467de8111142e22c44e98943035a10a209ace011c060ce41bf41118222043437d89248223140c45a894705361aea01ac92f006a226206ec4d500460294241898312b221c44b38305027a04344bf403f88da156a01ac1ad0a8d008e16d85af004613ac0b581670af900c606e8135006a00fc08880e70062380c70083311d02139405a840f0a0e0bdc2f1861f0dde19a41e687bf0e421fa2088c14708aa141c28b86b10dca364c0888958828f06dc0a3403f806a04d406e83bd01ce00fc0a4814b029b141c0cb84ae8297141c013836902fa043467282a9124905260138d150e1e266a01fc1b70a0e129c28b403581ba00c427f80350292380c7008f370662072c053803f009605b40ec8540829300c409a80dd01ce05240a580350e8d052e3ef8149806a141c013836902fa052410e8ce48293009c0be8035014a1efc3d8829b025b04b43ea41478a0e08b43df40359ef600d40b3849304dd00d61bb841d02aa04ac01a84eb0af504d606e89f70a0a009c22089470fea1b444eb40dd81ba27b406e8031047227c406e80310a0a120c09a81110a0a120c4fb8d930dde19a419e8516826b00c4056895901ba00c4056848312d210bc4af40dd806202b4052848304720d3c7de80dd026a2504484893d126e248c23b85e70e420abc182812d0dd609cc17d41358472283405680a5026a273c14d834f025a284a09ac34f12fa2554152812c81bb00c411c80dd128602b42828483026a) (q (ReplayFast.packedGroup 6 0x3a612380e881df1684147809d014635aa074c881114e0d6c6d140e58e5a11ca03bc34f00ed00be719802e8153118408c409d8b1e14c204cc09b0855016e0bf805a80570ae4015403b857200ea04ac2b9024102460bf825e810f0d4c31a40858a960292036c4591bed01a61ab8127003f1424072851a801701a4497800b00da01a400288ed0fbe142422c851d0d6e18ec04382a701e9002e034801f0016024401789ed0016007c048802f099e01b403480271336021401389df08ae0e6c5ff8be90b7a081412a409180d2001404e88ec811b16142c5408580d6118c2c2858b040a11347fe406d80d2007c4f3402986aa07d4014406980d2007c49c822500d20214036802702fa04d40138d3b0f5101b604a806d00d6009c23185851db63d241e083bf040a123c10d406d80da02440428069126a009c0be850908ae04d428e406d81220254013817d010a01a400f806d00d6118c2c28f49040a0434806822f176501b6267808506ce1424034801f0016009c046891300da245a04ac069128601a40748084812301a400f8938810b00144628069810a0244034406d873615c4036409186a21134152900c811b04ec23680ef1a6500d628380348113115c1cd80890d66145c26e84db04f50226343869909bd021600f800511ea019c505402f827613246f18d33005e02343b3816908f1016602c87c680ef0d8c7ff406d9bd214e40ab8c2680bf185c0d785231c5d013e22688f4805b07d446c401f805a001400f804e805b00b4013817d01520d9c48d805f0cd60f3a02fcc8d00be00b40028ebf1189017e016801f0f6100b601686a500bd016602c87d480bf00b402f8067854a0d9c1a88f19201a0444335405f803e1fd201ac3690a7100b600f807708aa009c00288d90a0a025428e4029860e0b1a00fc00b005200141808335082a04ac7bd80a108c200b400f88ed12ce080c4fb402980160c0419a841502563dec0508e3309fe00140148367006a02d400f80d708920624085805f1b86036201acc350036017c0804029800a2314002800b06020cd420a812b1ef60284230802d016a007c2828028805b30d429a81028053240422588ce801700140168085006a01b401480b500160dd46f54035806a00b40428067011100d6014802d0112024405a89f706ea00d406b4091811200b40428029016a27dc0138e170c961914190899a811300b409f4085913200b60448091010a142401480b506ce075c646866b16b234ec0168027061e1ea2044c0850122142401480b506ce075c646866b011102160028085005b0244014809900590436226891481130d4c04440998a1202d41b381d7191a19ac5ac8099061e04f204cc36706a6142405a81d7191a19ac044c2a5070100b60488099000a00b4044810d11810226002802d070e19b4322808911e900b601381450d4600b2054c005118902660488005004e141403488b9013219b433986450cd2320c63a8f5b0a3a046c04088c308a2045445f4099800a231c01388b906a602a2034c09900d103ae33986690a3502ce1a78262812300a40968509016a0d9c0eb8c8d0cd6009c048885510c60d3c054c30f04150246284836703ae3234048407f88b202ca03bc0050f4500a6002802900fe01dc05480678fbe37ec03340778f2201dc426407f800a00a403f835301d6044c69d87b08227231c3cd84551f4a1a02075c07f01d600a401385090272051c08980ac828f34ec3fa41399a761f1a056c1ad0a3a1acc35e86450cea320c0568c7481d701fc6fd800500521e8a03fc005005203ac3c5807f108d03ae01480eb0d4a00a43cb40eb800a1e243838852815322f46fd879e8107279c14689668063259c05489de805304e40148031001603ac0028de7125e020c28e86b30c8a02244f34083889204441c686430105002e00583e713d103ae014889880db22f417688e6806300a4018806d125e11840028de701d600d601a845113bd03ae28e86b30c8a03aa036c027005221dc0188035073e01b209cc029027d043611286bd0cea004445d407d99d21a6c4bb404392d6080c4fe404188f621aa014c533005100b611288d68053010c08680290272010449c822506a6001435e86750059010628486f713f61424020807c8273009c48d8509004e04e2014c043021a009c0fc8029114104360028027021a23644628505028e114447941478a3a1acc35e8675028d052e22888f0828f191463a8c83035a022405688f6828b22e404488d6821b00142828027028a2122021c031028e043401a850908c2010c32286b30a3a190c646866d0dca009c228869b134600444e2410d806204340a340298a12009c014807d0d7a19d40a540298a12220c0148874829700441c38856828f118400280270a0a051c02186450cda1acc28e803508a2235400888de828f001401388490a0a00d40a2c84f08a2212c18d851c822b134c0a240a986e2030422880d6806302a44f680a90062009c09f85090a361acc3228115113100c6054813f0a12146c3598645004e22647ad89111dba020401384610a6202a4488813f0a12146c3598645006204140c9806b08a21d0209fc00511d9045609f81468153045408680a9027a24fc1a9843882930a3411041358d7a19d41954059860a0162086c8610a12146c04a813480830d9c020408380d6159476e4069800a) (ReplayFast.packedGroup 6 0x13a038c01d00d600cc2818301069a01c44fb898306220d9429c407180d600cc038840312cd01c600e8301069a0c4401a406b80661b1c0c1406593ee0eec4804033802e000c0198820809f122c3088c28806700cc00b84c5101100f6065858c8067005c250803d006616ba01ec017108a00f4020c017105d00f601e80410df6010e00b881a8083005c408403d802e007423084a1014616846e2832302aa00ce0ab80328077089c047401d802e0004048883f003a005c04884c4806303047d1401d807a005c00181e9003a16bc0ab803a803b00c400e803c807f005c404403d802e00f200ec017000601040f4804f002e02444178001012220fc281801d008602442dc80ad1021007604887f71006007401f404f802e024407f85a5105e024402180911dd62112020c01700020244167883f0a0620bc40d80410a3a010e226883680831af433a808e807b02444044031802e0244000883f002e0244167803d103600c4422403d802e00040488327013e1ab4271848d016a20dc40d8721108900ee00b8091000200ce4148845105e01c441f4031902220a441783510261007622687fe802f002c01880ef007600f41c680310016007412380170a1227b44fb89e713be185c05f83310081007600580330086028c00e4043806600ee035803d002e118c04689f713ce0e641ba807a8067002c01880ef002e1424019803d071a147435986450d62178426a800b00621b94646824713ee266c668863d1caa3a5c1988fb50ca2055c08d814f01a100c60278043001600c422f803a803b135400e404f8016010c230809a808700f404180168063005c01e8030807700ec054403d8016010c077800b0086091c01e807d00d60234032807d00d6005c0198367010e0c0c284804f0a3a0c3c22689a8809f1ac43598c8d0c8a320464181570236013a03ec043007a005c03e844d04d901f628480331f4e147405a86b30c8a31d404081070066142428e86b30c8a31d40408fa7016a002c03e85bd1ad501f628480330a3a1acc322800b048e06e42a480f3066202fa021c03d002e002c021807d0892021401dc06b014616842c28417020a17040258ca1094200ec2c74085802e00f402180a9001501f601985090016147435886b30d7a323432286751902320c5ac815702360c0c02780a8808701f42248089008601ac26b80c68087010c03ec0330a12147435886b3191a191464180cf024e0f7c4bd404f80d63ada01ec00b007a013c396858e809f013c01e8017010a1124044807d00d6161406c841680fb039404284d500660d4c061830f1c2219ac1068116809f00f4250800b0076163c00b803d00fa1354035804f08920224063c58501f901f602784a1007600cc1a980c3061e384403e866a807b005c0428449007a002c04dc4fb014616842c78cdb09e61a2a01ec017010a1124044809b00d6161401e8416813700cc2f0809b061e030e2268451133d026e1a98509012b03ac708408986ce00cc1a9850906063e8c14a8c6c810b135428480330a3a1ac435986bd191a191433a8c81190617245ac404388a21134021407d991a1b94226807c809f1424019851d0d621acc35e8c8d0c8a19d46408c8316b2055c08d8303071e178418780f4803b01ac22f83a507ae007421683fd0baa07aa020c409006606b40058103196e022200bc00b002e152c07788ed0016005c2a5804100d602342c284630732013a032c35b0b3e3bfa027c505009e240447a851d1dd61acc2d286870b8216446df40418016152c2828033021a147435986bd0cea01943228c75010223d4479804111f235ac2c8810280cb1784020c0330016152c1608900802f005c00582b9010a025401988ed06a60bfc12484f4802f002c2c780d711da002c00b806b011a135c2c284630216030c04d8040802f005c03280c7099e044a063c38d022a031a00bc0090016045401981b9002e03a208ac40f12d20dac4e140e9871a031e28285170d621b9408a4017899e156c7008e030a2a008c07484e509e611d4198833b018e005c0f68f7c822b27dc28286270c3e258c23b85e712a5035e0198fbd022a141406b8111009e147208ac03300160214088820e81af088406b88da8227156c2cd8e028187042408580c3018e026c137855082230d4c35e8675079d0436226814a81eb05244d440e982da068a06bc6f911ad02fe2838576817b10fc05f80bd0d2e0c7c25285c508d500ce00580330456027c2a6810b0202112405a80e901ea035c1b8836d12a503d6074800b00660e1447640e9801600cc1c2809f06be0c04115810b0892040405a8fa70a9a233c47a8721120101ee226822501ae1acc05a868700f6041206cccbd1831023e1a7829f1b9d00ce00580e9006601ac046853309ae118c2c284170216012c051809b011e07b406c8167034604bc020c3b716e6149a019c0e9001603d40198851116a01043928870806703a428280331136219c1cf822c806703a40058085006622d44388477053e0c3c11a40f58b420a3c04e82b7014611846b48cdb0302050426a8ff681d303a40358585082e32f41c840e9916a002c28280ef01d2229c0198899089a0da4187877081d3002c0748881001603bc123835b062e17840a780f48113115c28b839b01121acc240847d0985040e22b851707360fc207ac8991142223c456830b17b1))) (q (ReplayFast.packedGroup 6 0x140048003002e1e5a00ac00b000a004400080270e2e000c00b814d0135002e00480050022000401387170006005c04d850313ee1d54005401180220014001809b002a23b41f188e2802b0014001809b002e399c4e08d3b0fa900460028003002e085c3fa40058022000400a8005002600b44d84015800a004400b800900a200540028032802b00440028017104100460088015000a021c00c4015802a00141d384b11319006600287c6802b00144db4011800a0024440400b8012282c3fa806d00dd00160008005002a002c30b8507002206b41ab851b0d621acc3228d9b003a0dbc1578db70cc616941218019007d007600b8805005a004c4134015800a007400a801f0012116a00fc015002e002440040158a1206bc1ab8069003e146c092811d002a1ac200ec005002e002445a8357003e047c42240158dca323430b83751c2e39546ec8d9703ce02f2008c00b0a0e001400b80110062146a005c0050056009410a8d9a800b00d400e8507000a146c35986451b36141c28d86b10dca1e144148dfd1b260e9c4084005803a001401a800910021e5c44784b1074e039c4308355001600242638309055e0dbc04885070d621acc35a8c8d0dca197432086530c3e005442885e3114216546c6401d806a00740154035813600d471786b10dca00f46c989c106d2044201ec09b1c5e1af433a808b13ed00d6015809b0012037200ec8450fea11541fb400b81c6147a002c00b0a0e146c35886b30dca1914002801d1eb60132002c0090016223c45680090a0e146c35886e51b26026c0024031801201fc3fd40058d6a19043598645000a1e5c0918312801700ac018802b0016141400e4031813600c4509402b801222d200ec3a70136002428d86b30c8a366c74b8f5b087a37f44074011869e002401a83110a5d002e3638031107900260058091003a000401e80090016016c46c800b00b600240088d15008200ac087898c803b0104015800b012200042e5800900b60074383891a80830024005805b136d00ae004803300150076005800900b61f1a004c0090016000404885cb003a00f401587610ce619a41b48507079a010a015c3110fea14144a384bf0a35007600e800900161cdc480401d801614240048311069e025200acf3b05923cba008c08f001500264fb800b012206c400e807d0012277c00889f108a2147c35886b5191a190400a87df1ed223b428a82df1382102c1848595015d0056005801d012201f44ef84510a3e0054358401180160074048807d13be00042e5892f00b605fc01687df00ae004200ec00b13ee141c4f681230a361ac435a8641002a0c4c3ef40158dca3234000800b0122172c49789f700b60284230803d11da385c6ec843b016100466c4807503ea0a9c5a0400b8016000c410800b002a036c24d802b003a141c00580108057002c417401d908a002e00a801d00560224020800100160bcc04d805908b223d202cc3691fe6179c471404180163214000800b05e6026c4738e7319ba16ea015c01d0002002c1798900803b022400a8599035e026c6fa845501720f34194836d03a61ac400e84091395007631f85030d2e128c36f40158002005400b802b003a00f4404402b802a005c00e802b008200042e5806710210106020801480570054012c017108900563c2800100160bcc3d187f50002002c04d802b048e0d7c0128e6700b2023403d8e3f0f820c5c2ee85e1068e005474583390566159c1f5405981361fd4733800b0a0632143e7805f0fa100ae000800b05e6026c3ef834f0a060ae402c4001810a020c000802b014a1cdc4b340838002020c40d809b8016005c1d34083810a00b404d80830056029422a8690813700044b340858002260a041c0010f7d01fe35986bd0c8a19d46cd87611131010e39787de800b0014400400188060002002cf5b10750006000802b014a14144fb83650e5d00060028001108a00ac052800b002e0e9c28189f706ca0d3c02187f507a20a8c33686730c8a19a42e888b514023fe434180ed09a611242b14043869e0e9c15c804307a219b432280f280871fbc3cc80318cf23d6a000c02b014a0014018801d0002200c41c8787010601fa018c01d0056029400583a70a060eac28e86b30c8a1fd445a835700dd00160158031190a001442240318056029400e800101ce140c1d5851d0d7a19d44fb834f07a21fd2015c031119e021400b802b0062236404d80430a0e00c447685a905cd026e018803f0109010e48080318062026c02183750a1208843978966808700c402180848137260c018c203010a0dc42848017005627dc42289b7069e0c440184085810a233c04d83f3010a240204dc0850f45023e6428090810b023c2cc80851305023e14087f4811b1864005405180a22082008c51d0d7a19d4008882880b301643d14089990a002a000c001004a002a043cdfb123502162c480b68107140c283884080fb161422e8711074a134409983ff008a029c67681ef1ec101ee27e8f8a80e311540db406b869e373a032c34f1e7d013e614820518b100ce02d899a805b00cc016804f00b6236402d900113190146440815911b1013e00e802d014a03bc013803d0066266c02889b6805b00cc00e806b00e200f4032801d00d601c401e8033057e00cc00e806b00e200f42e582b90776231404e802d054a) (q (ReplayFast.packedGroup 6 0xaac1a78049007e19ac33683d90cbe19140198ed100820084016867702ae001a000c005001e009c0218001054200dc1b5801500160c1c15780db000600241a7803f07b2012402980330cd6135432f82f902ae007c2f18d8d005a179c00b400580ae005c01b800306c60014007802706160044005834f055e004c006803f099e06b400d80350a262d642e6866b191a08343318e1704f2010a00dc3bd0071004e005834f006e0c2c0098035070a08e401880250059004e01b800b055e0d3c1858689005a133c01780330072153401882a503ea01dc336865d00520b1423f804e8023000c01b830b002e0c5c0098043053e00441d0801b006900460218017006e000c1b1803f06a600441be80350cd6144c17a85cc80270c5c00180370616004c01a850f003600fc1a982bd0ac2075412c802d0bc6055c763401b9c6a07dc7a2802d055a3e12009c3a10a96018406584e7021204041a08335049a11847a740118006010c00b8011004600b42d480371f021bb432c804306c60004185829f1cda188a008c1ad008600dc01980170a1e16a4259802d0a8a3e0420486ed0082196406f82090061003e00d8037000600d400980050022002c00e802d0a2a00ac1bb8e5b0006001400780590061003e0028003001e012c020402b802e000c002801100160d3c01b830d06c6010c151837b0cd6195c00081f2803b005c2f382ab0ad5004e00d8035002e00dc001830d002600b428585e71eda0c740234013806e000c00e85e30056050c009800b007300ec021402b8a1e145401b8003061a0d8c01f83530c9e173401985a50b5211b42638043097232f41f4401d8a1e0d8c6e886f10cea092c01f814301f6002a00dc1cf0036007401c8045075e0054385803c803b000c008800b069e014200dc17f000600dc0ae8017021e144c00d8e671d7a0d341a9834f06a204a4103802d0b4a00fc005803104ea3be4787809f00860a5c6588291013215e40bd81c30b7a370406280c9079600ac6c380730039001e26a8377000d012e02a82ab0ea219c431d8e60801f01541558015001605fc06d85a100b6003c01f811f0096010c1bb8247165e2e24780849e80970154155801500160d94035804b07b219c404080330c763a7407b84530055003e02d85a100aa0aac00a800b062205fc06d85cb1d0e02ac27f8043023601ac338866f0c76190413e80f7030a00ac22481571d3a10b46e2867f001e32d4069804d03c5016e02d85cb00b9016e02a82ab002a002c01f801706d202cc025867101c218ec00a800b01ee03e405a808100b6017605d804280b70ddc0bf85cb0b4200fc6588269023e076c16e8b8880b3005400581f504a20aac18880590caa19c43a8405980aa05fc120823f0aea081c18c821880af185c00b40538e1a383403540518a2205da026c3311da5012e1a981ba80930d8c296404786d213da000c0011d9d011600087d2808700044c040418002282201fc001116500f6000898a807300044df403780022752019c001142100b60008a14804f0004421401b8a260d9c186815d021e33ac18e8f30801b00040138033136a28544598a1914122844093800d003623fa006c001136a163c4a2800d005a027415281f5172e27540cc85e70aa900ce0008027136a22cc50c8001142a28442348617035a142c286402d800226d42c7809d09162512013c001004e13544da8a090b1e251404e82a503ea30a2012c2a50a85006e00089b5004a006a013c0010822009c4da8a19004a2754157800109aa275450a802d0aa62602016c37701960b6c030854b083e040427584e3049a15b2013c001136a23fc50c8001142a0c3c00dc68913a9002600480e7003600cc7018e01077a3cdc19887a7006e13fc0e580a7004e178c0164037803600240738033077a00c40008a0914323ddc4c04033803600ca01ac00111fd00ce00088e1004a00c471d866b191a3afc47f40318002251200ec26b003a31dc1ee8c70803b0f847ef401b8012039c00e82470d4e32141af84cf003617bc00282e51962099c04985f9000200240738169034a018c0d4846507920a144cc803105562f22018c00100ba277200dc00901ce32141af84cf003600c4095818f033200143b781cb0a9e1334013809680631a9c1af8383038a1d143b7401b8012039c00e86a706be133c0d2801b01260fb40e2876f031a001465885bd1cfd006e26781690036018c77a81a907860f2200ec001003a178c0028965005b00044c08a191d9e326200ec00901ce01e406a80010012039c03c86a7006e05a477a84cf0ede37b41af8383003a01140d48303000a2594001801f8002007a015c00113fd009e0b7804b1de900960008f70803f006447f401d826e04ac0234019800226d44ea816300c900260088001136a0004004801700060d3c3f989d5060a0bf447f82f3128a0aa42a140178002286200ac00101e100460008436801700044da400980022604000800500060a8c50c8009128a091405d86930bce2752004c0010a16185c6428ccb14122844234844505061024347832d0cc9001600087f2800727d4000c001000a009c001835b048e005c04d8503002206cc1bb8e7d0b3e1c5c1458cb90526012406680150012002c0408c7500e237da005c24706b608a401c8264801300540058009000a000c04d801908aa014c2f3888e8033) (ReplayFast.packedGroup 1 0x1e009c0028001006e001c01a801500160c1c00182ab0031001e00a800b01b6005c1b780030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23095 : (runProg 6 (evenMask 217) (s23095,get4 s23095 0) p23095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h46 h62 h80 h88 h91 h103 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have good : Claims4 f s23095 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4919 u62 62) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z932 u84 84),(R (R (R Z5788 u62 62) u126 126) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1867,(R (R Z7462 u16 16) u80 80),Z1867,Z1867⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z247,(R (R Z5125 u62 62) u126 126),Z247,Z247⟩,⟨Z1171,(R Z6248 u88 88),Z1171,Z1171⟩,(R (R Z2157 u44 44) u46 46),Z3641⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z5312 u62 62) u126 126) u127 127),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1385,Z6588,Z1385,Z1385⟩,Z2382,(R (R Z4115 u62 62) u126 126)⟩,⟨⟨Z567,(R (R (R Z5579 u62 62) u112 112) u126 126),Z567,Z567⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z7100 u44 44),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u120 Z2666 120),Z4742⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4989 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z995 20),(R (R Z5972 u16 16) u80 80),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1962,Z7495,Z1962,Z1962⟩,(R Z3235 u64 64)⟩,⟨⟨Z288,(R (R Z5155 u62 62) u126 126),Z288,Z288⟩,⟨(R u20 Z1207 20),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u20 Z1207 20),(R u20 Z1207 20)⟩,Z2189,Z3719⟩,⟨⟨Z472,(R Z5445 u91 91),Z472,Z472⟩,⟨(R u29 Z1472 29),(R (R Z6716 u16 16) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u49 Z2496 49),(R Z4326 u96 96)⟩,⟨⟨(R Z612 u80 80),Z5610,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1735,(R (R (R Z7300 u16 16) u44 44) u80 80),Z1735,Z1735⟩,(R u120 Z2776 120),Z4775⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5046 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1015 20),Z6052,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u39 Z1996 39),(R (R Z7571 u44 44) u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3434⟩,⟨⟨(R u39 Z320 39),Z5213,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1323,(R Z6424 u44 44),Z1323,Z1323⟩,Z2240,Z3767⟩,⟨⟨Z501,(R Z5493 u127 127),Z501,Z501⟩,⟨(R u93 Z1493 93),(R Z6794 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2551 113),(R Z4520 u96 96)⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R (R (R Z5661 u62 62) u91 91) u96 96) u126 126),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1800,(R (R Z7415 u16 16) u80 80),Z1800,Z1800⟩,(R u120 (R Z2889 u88 88) 120),(R Z4826 u91 91)⟩⟩,⟨⟨⟨Z174,(R (R Z5100 u62 62) u126 126),Z174,Z174⟩,⟨Z1139,Z6152,Z1139,Z1139⟩,⟨(R u120 Z2072 120),(R (R Z7668 u44 44) u88 88),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3575⟩,⟨⟨Z357,(R (R Z5253 u91 91) u112 112),Z357,Z357⟩,⟨Z1353,Z6500,Z1353,Z1353⟩,(R (R u45 Z2312 45) u46 46),Z3868⟩,⟨⟨Z522,(R Z5535 u96 96),Z522,Z522⟩,⟨Z1553,(R (R (R Z6934 u16 16) u80 80) u88 88),Z1553,Z1553⟩,(R u113 Z2603 113),(R (R Z4688 u62 62) u126 126)⟩,⟨⟨(R Z774 u80 80),(R (R Z5716 u96 96) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1837,(R (R Z7438 u16 16) u80 80),Z1837,Z1837⟩,(R Z2997 u126 126),(R (R Z4858 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4935 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z941 20),(R (R (R Z5809 u62 62) u112 112) u126 126),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u124 Z3093 124)⟩,⟨⟨Z267,(R Z5129 u91 91),Z267,Z267⟩,⟨Z1190,Z6272,Z1190,Z1190⟩,Z2171,Z3674⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5424,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1416,Z6608,Z1416,Z1416⟩,(R u45 Z2386 45),(R (R Z4182 u62 62) u126 126)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z5591 u91 91),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2708 113),Z4751⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5000 u62 62) u91 91) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z999 20),Z5988,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1971,(R (R Z7505 u44 44) u88 88),Z1971,Z1971⟩,Z3325⟩,⟨⟨Z292,(R Z5164 u127 127),Z292,Z292⟩,⟨Z1215,(R (R Z6336 u16 16) u80 80),Z1215,Z1215⟩,(R Z2210 u44 44),Z3738⟩,⟨⟨Z483,(R Z5455 u96 96),Z483,Z483⟩,⟨(R u29 Z1476 29),(R (R Z6749 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2508 113),(R (R Z4362 u62 62) u126 126)⟩,⟨⟨(R Z616 u80 80),(R (R Z5623 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1753,(R Z7370 u44 44),Z1753,Z1753⟩,(R u39 Z2807 39),Z4800⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5060,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),Z6084,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2030,Z7582,Z2030,Z2030⟩,Z3460⟩,⟨⟨Z332,(R Z5223 u91 91),Z332,Z332⟩,⟨Z1330,Z6440,Z1330,Z1330⟩,Z2272,Z3794⟩,⟨⟨Z505,(R Z5510 u96 96),Z505,Z505⟩,⟨(R u93 Z1498 93),(R (R Z6822 u44 44) u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2555 113),(R (R (R Z4547 u62 62) u96 96) u126 126)⟩,⟨⟨(R Z720 u80 80),(R (R (R Z5678 u62 62) u91 91) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1814 u103 103),(R (R (R Z7423 u16 16) u80 80) u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2928 113),(R Z4837 u127 127)⟩⟩,⟨⟨⟨Z182,Z5105,Z182,Z182⟩,⟨(R Z1144 u88 88),Z6180,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2084 45),(R Z7705 u44 44),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3613⟩,⟨⟨Z365,(R Z5261 u96 96),Z365,Z365⟩,⟨Z1357,Z6520,Z1357,Z1357⟩,(R u109 Z2316 109),Z3882⟩,⟨⟨Z542,(R (R Z5541 u96 96) u127 127),Z542,Z542⟩,⟨(R u29 Z1557 29),(R (R Z6975 u44 44) u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2613 113),(R (R (R Z4704 u62 62) u112 112) u126 126)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5724 u96 96) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1853,(R (R (R Z7446 u16 16) u44 44) u80 80),Z1853,Z1853⟩,(R Z3020 u60 60),(R (R Z4874 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4964 u62 62) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z984 u84 84) u91 91),(R (R (R Z5845 u62 62) u112 112) u126 126),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1924,(R (R Z7475 u16 16) u80 80),Z1924,Z1924⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z277,(R (R Z5137 u91 91) u127 127),Z277,Z277⟩,⟨(R Z1197 u88 88),(R (R Z6300 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2180,Z3684⟩,⟨⟨(R u65 Z440 65),(R Z5432 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1425,Z6624,Z1425,Z1425⟩,(R u45 (R u39 Z2397 39) 45),(R Z4212 u96 96)⟩,⟨⟨Z595,(R Z5598 u96 96),Z595,Z595⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2734,(R Z4757 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5011 u96 96) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1003 20),(R Z6004 u44 44),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1975,Z7516,Z1975,Z1975⟩,Z3335⟩,⟨⟨Z296,(R (R Z5181 u62 62) u126 126),Z296,Z296⟩,⟨(R u93 Z1286 93),Z6360,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2220,Z3758⟩,⟨⟨Z491,(R (R Z5463 u96 96) u127 127),Z491,Z491⟩,⟨(R u93 Z1484 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2521 113),Z4396⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5641 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1760,(R (R Z7402 u16 16) u80 80),Z1760,Z1760⟩,(R u120 Z2867 120),(R (R Z4811 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5071 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,Z6120,Z1095,Z1095⟩,⟨(R u39 Z2035 39),(R Z7612 u44 44),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3467⟩,⟨⟨(R Z348 u103 103),(R Z5234 u127 127),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1342,(R Z6460 u88 88),Z1342,Z1342⟩,(R u124 Z2282 124),Z3823⟩,⟨⟨Z509,(R Z5520 u127 127),Z509,Z509⟩,⟨(R u29 Z1502 29),(R Z6849 u44 44),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2575,Z4568⟩,⟨⟨(R Z745 u16 16),(R (R Z5692 u91 91) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1819,(R (R (R Z7428 u16 16) u80 80) u88 88),Z1819,Z1819⟩,(R (R Z2967 u60 60) u62 62),(R Z4842 u91 91)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5113 u62 62) u126 126),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1148,Z6200,Z1148,Z1148⟩,⟨(R u109 Z2116 109),(R Z7748 u44 44),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3617⟩,⟨⟨(R Z374 u16 16),Z5268,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1368,(R Z6544 u44 44),Z1368,Z1368⟩,(R u109 Z2321 109),Z3886⟩,⟨⟨Z551,(R Z5550 u127 127),Z551,Z551⟩,⟨(R u29 Z1567 29),(R (R Z7068 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2617 113),Z4733⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5741 u62 62) u96 96) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1857,(R (R Z7450 u16 16) u80 80),Z1857,Z1857⟩,(R (R Z3051 u91 91) u127 127),(R (R Z4892 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4970,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z991 20),(R (R (R (R Z5868 u62 62) u112 112) u126 126) u127 127),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1945 u46 46),(R Z7489 u88 88),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z284,(R (R (R Z5146 u62 62) u96 96) u126 126),Z284,Z284⟩,⟨(R u20 Z1202 20),(R (R Z6308 u16 16) u80 80),(R u20 Z1202 20),(R u20 Z1202 20)⟩,Z2185,Z3708⟩,⟨⟨Z455,Z5437,Z455,Z455⟩,⟨(R (R (R Z1460 u84 84) u91 91) u96 96),Z6656,(R (R (R Z1460 u84 84) u91 91) u96 96),(R (R (R Z1460 u84 84) u91 91) u96 96)⟩,(R (R (R Z2457 u16 16) u44 44) u46 46),(R Z4252 u127 127)⟩,⟨⟨Z605,(R (R Z5603 u96 96) u112 112),Z605,Z605⟩,⟨Z1712,(R (R (R Z7295 u16 16) u80 80) u88 88),Z1712,Z1712⟩,(R u120 Z2764 120),(R Z4767 u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5028 u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1007 20),Z6020,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u39 Z1984 39),(R Z7546 u44 44),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3393⟩,⟨⟨(R u39 Z309 39),Z5209,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1307,Z6408,Z1307,Z1307⟩,Z2236,Z3762⟩,⟨⟨Z497,(R (R Z5479 u62 62) u126 126),Z497,Z497⟩,⟨(R u93 Z1489 93),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2525 49),(R (R (R Z4505 u62 62) u91 91) u126 126)⟩,⟨⟨Z671,(R (R Z5653 u91 91) u96 96),Z671,Z671⟩,⟨Z1765,(R (R Z7406 u16 16) u80 80),Z1765,Z1765⟩,(R u128 (R u120 Z2877 120) 128),(R Z4815 u96 96)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5091 u96 96),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1111,Z6136,Z1111,Z1111⟩,⟨Z2045,(R (R Z7645 u44 44) u88 88),Z2045,Z2045⟩,Z3540⟩,⟨⟨(R Z352 u103 103),(R (R Z5245 u62 62) u126 126),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1347,(R Z6476 u88 88),Z1347,Z1347⟩,(R Z2290 u112 112),Z3848⟩,⟨⟨Z513,(R (R (R Z5530 u62 62) u91 91) u126 126),Z513,Z513⟩,⟨(R u29 Z1508 29),(R (R Z6886 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2586 49),(R (R Z4667 u62 62) u126 126)⟩,⟨⟨Z767,(R Z5708 u96 96),Z767,Z767⟩,⟨Z1828,(R (R Z7434 u16 16) u80 80),Z1828,Z1828⟩,(R u124 Z2986 124),(R Z4849 u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5117,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1164,Z6220,Z1164,Z1164⟩,⟨Z2136,(R Z7818 u44 44),Z2136,Z2136⟩,Z3632⟩,⟨⟨(R Z379 u16 16),(R (R Z5296 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1381,Z6572,Z1381,Z1381⟩,(R u109 Z2328 109),(R (R Z4044 u62 62) u126 126)⟩,⟨⟨(R Z561 u91 91),Z5566,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z7075 u16 16) u44 44) u80 80),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,(R u124 (R u120 Z2659 120) 124),Z4738⟩,⟨⟨Z927,Z5754,Z927,Z927⟩,⟨Z1862,(R (R Z7455 u16 16) u80 80),Z1862,Z1862⟩,(R u128 (R u124 Z3085 124) 128),Z4908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4920 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z933 u84 84),(R (R Z5800 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1868,(R (R Z7464 u16 16) u80 80),Z1868,Z1868⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨Z261,(R Z5126 u127 127),Z261,Z261⟩,⟨Z1172,Z6260,Z1172,Z1172⟩,(R (R Z2158 u44 44) u46 46),Z3642⟩,⟨⟨(R Z401 u80 80),(R Z5419 u91 91),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1413,Z6592,Z1413,Z1413⟩,(R u45 Z2383 45),(R (R Z4116 u62 62) u126 126)⟩,⟨⟨Z568,(R (R (R Z5586 u62 62) u126 126) u127 127),Z568,Z568⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z7107 u88 88),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u124 Z2668 124),Z4744⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4990 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z996 20),Z5976,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1963,Z7497,Z1963,Z1963⟩,Z3237⟩,⟨⟨Z289,(R Z5156 u127 127),Z289,Z289⟩,⟨Z1209,(R (R Z6326 u16 16) u80 80),Z1209,Z1209⟩,Z2204,Z3722⟩,⟨⟨Z475,(R Z5447 u91 91),Z475,Z475⟩,⟨(R u29 Z1473 29),(R Z6724 u44 44),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2505 49),Z4336⟩,⟨⟨(R Z613 u80 80),(R Z5616 u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1736,(R (R Z7301 u16 16) u80 80),Z1736,Z1736⟩,(R Z2785 u126 126),(R (R Z4782 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5049 u62 62) u112 112) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1042,(R Z6056 u88 88),Z1042,Z1042⟩,⟨(R u39 Z1999 39),(R Z7572 u88 88),(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z3451⟩,⟨⟨Z328,Z5215,Z328,Z328⟩,⟨Z1327,Z6428,Z1327,Z1327⟩,Z2241,Z3773⟩,⟨⟨Z502,(R (R Z5497 u62 62) u126 126),Z502,Z502⟩,⟨(R u93 Z1495 93),(R Z6799 u44 44),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2552 113),(R Z4528 u96 96)⟩,⟨⟨Z714,(R (R (R Z5662 u91 91) u96 96) u127 127),Z714,Z714⟩,⟨Z1811,(R (R (R Z7416 u16 16) u44 44) u80 80),Z1811,Z1811⟩,(R u49 Z2895 49),(R Z4827 u96 96)⟩⟩,⟨⟨⟨Z176,(R Z5101 u127 127),Z176,Z176⟩,⟨Z1140,Z6156,Z1140,Z1140⟩,⟨(R u120 Z2075 120),(R (R Z7669 u44 44) u88 88),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3589⟩,⟨⟨Z359,(R (R (R Z5256 u62 62) u91 91) u126 126),Z359,Z359⟩,⟨Z1354,Z6504,Z1354,Z1354⟩,(R u109 Z2313 109),Z3875⟩,⟨⟨Z524,(R Z5536 u96 96),Z524,Z524⟩,⟨(R u29 Z1554 29),(R (R Z6938 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2604 113),(R Z4692 u127 127)⟩,⟨⟨Z776,(R Z5718 u96 96),Z776,Z776⟩,⟨Z1847,(R (R Z7442 u16 16) u80 80),Z1847,Z1847⟩,Z2999,Z4859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4954 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z962,(R (R (R Z5816 u62 62) u126 126) u127 127),Z962,Z962⟩,⟨(R u109 Z1905 109),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u124 Z3094 124)⟩,⟨⟨Z268,(R Z5131 u91 91),Z268,Z268⟩,⟨Z1193,Z6280,Z1193,Z1193⟩,Z2176,Z3675⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z5429 u62 62) u126 126),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u20 Z1418 20),Z6612,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u45 Z2394 45),(R (R Z4183 u62 62) u126 126)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z5593 u91 91) u112 112),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7192 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2713 113),Z4753⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5001 u91 91) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1000 20),Z5992,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1972,(R Z7506 u88 88),Z1972,Z1972⟩,Z3326⟩,⟨⟨Z293,Z5172,Z293,Z293⟩,⟨(R u20 Z1218 20),(R (R Z6340 u16 16) u80 80),(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R Z2211 u44 44),Z3739⟩,⟨⟨Z486,(R Z5457 u96 96),Z486,Z486⟩,⟨(R u29 Z1477 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2509 113),(R (R Z4364 u62 62) u126 126)⟩,⟨⟨(R Z617 u80 80),(R Z5624 u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1755,(R (R Z7398 u16 16) u80 80),Z1755,Z1755⟩,(R u120 Z2817 120),(R Z4801 u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5061 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1077 93),Z6088,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z2031 39),(R Z7590 u44 44),(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z3462⟩,⟨⟨Z334,(R Z5224 u96 96),Z334,Z334⟩,⟨Z1335,Z6444,Z1335,Z1335⟩,(R u124 Z2276 124),Z3799⟩,⟨⟨Z506,Z5511,Z506,Z506⟩,⟨(R u93 Z1499 93),(R Z6823 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2556 113),(R (R (R Z4548 u62 62) u96 96) u126 126)⟩,⟨⟨(R Z721 u80 80),(R (R Z5679 u91 91) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1815,(R (R (R Z7424 u16 16) u80 80) u88 88),Z1815,Z1815⟩,(R u113 Z2933 113),(R (R Z4838 u91 91) u96 96)⟩⟩,⟨⟨⟨Z185,Z5106,Z185,Z185⟩,⟨(R Z1145 u88 88),Z6184,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2107,(R Z7712 u44 44),Z2107,Z2107⟩,Z3614⟩,⟨⟨Z366,(R Z5262 u96 96),Z366,Z366⟩,⟨Z1358,Z6524,Z1358,Z1358⟩,(R u109 Z2318 109),Z3883⟩,⟨⟨Z543,Z5542,Z543,Z543⟩,⟨(R u29 Z1564 29),(R Z7009 u44 44),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2614 113),(R (R (R Z4730 u62 62) u126 126) u127 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5732 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1854,(R (R Z7447 u16 16) u80 80),Z1854,Z1854⟩,(R Z3023 u60 60),(R Z4875 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4965 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z986 u84 84) u91 91),(R (R (R Z5852 u62 62) u126 126) u127 127),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1936,(R (R Z7477 u16 16) u80 80),Z1936,Z1936⟩,(R u124 Z3098 124)⟩,⟨⟨Z281,(R Z5138 u96 96),Z281,Z281⟩,⟨(R Z1198 u88 88),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2182,Z3688⟩,⟨⟨(R u65 Z441 65),Z5433,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1427 20),(R Z6632 u44 44),(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u45 Z2398 45),(R (R Z4246 u62 62) u126 126)⟩,⟨⟨Z599,(R Z5599 u96 96),Z599,Z599⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7197 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2753,Z4758⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5012,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1004 20),Z6008,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1976,(R Z7524 u44 44),Z1976,Z1976⟩,Z3339⟩,⟨⟨Z298,(R (R (R Z5185 u62 62) u112 112) u126 126),Z298,Z298⟩,⟨(R u93 Z1287 93),Z6384,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2223,Z3759⟩,⟨⟨Z492,Z5464,Z492,Z492⟩,⟨(R u93 Z1485 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2522,(R (R Z4414 u62 62) u126 126)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5642 u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1761,(R (R Z7403 u16 16) u80 80),Z1761,Z1761⟩,(R u128 (R u120 Z2871 120) 128),(R Z4812 u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5072 u127 127),Z141,Z141⟩,⟨Z1098,(R Z6124 u88 88),Z1098,Z1098⟩,⟨(R u39 Z2037 39),(R Z7614 u44 44),(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z3506⟩,⟨⟨(R Z349 u103 103),(R Z5236 u96 96),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1343,(R Z6464 u88 88),Z1343,Z1343⟩,Z2283,Z3830⟩,⟨⟨Z510,(R (R Z5521 u91 91) u96 96),Z510,Z510⟩,⟨(R u29 Z1503 29),(R Z6856 u44 44),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2576 49),(R (R Z4584 u62 62) u126 126)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5696 u62 62) u91 91) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1821,(R (R (R Z7429 u16 16) u80 80) u88 88),Z1821,Z1821⟩,(R Z2970 u60 60),(R (R Z4844 u91 91) u112 112)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5114 u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1154,Z6204,Z1154,Z1154⟩,⟨(R u109 Z2121 109),(R Z7769 u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3618⟩,⟨⟨(R Z375 u16 16),(R (R Z5275 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1370,Z6548,Z1370,Z1370⟩,(R u109 Z2322 109),(R Z3970 u127 127)⟩,⟨⟨Z556,Z5553,Z556,Z556⟩,⟨(R u29 Z1568 29),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2626,Z4734⟩,⟨⟨Z883,(R (R Z5742 u96 96) u127 127),Z883,Z883⟩,⟨Z1858,(R (R Z7451 u16 16) u80 80),Z1858,Z1858⟩,(R u128 (R u124 Z3079 124) 128),(R (R (R Z4896 u62 62) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4977 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z992 20),Z5960,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1946 u46 46),Z7490,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z285,(R (R Z5147 u96 96) u127 127),Z285,Z285⟩,⟨Z1203,(R (R Z6312 u16 16) u80 80),Z1203,Z1203⟩,Z2186,Z3710⟩,⟨⟨Z459,(R (R Z5441 u62 62) u126 126),Z459,Z459⟩,⟨(R u29 Z1468 29),Z6660,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z4314⟩,⟨⟨Z606,(R (R (R Z5606 u62 62) u96 96) u126 126),Z606,Z606⟩,⟨Z1723,(R (R Z7296 u16 16) u80 80),Z1723,Z1723⟩,Z2770,Z4769⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5040 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1008 20),Z6024,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u39 Z1987 39),(R Z7548 u44 44),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z3395⟩,⟨⟨(R u39 Z310 39),(R Z5210 u91 91),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1310,Z6412,Z1310,Z1310⟩,Z2237,Z3763⟩,⟨⟨Z498,(R Z5480 u127 127),Z498,Z498⟩,⟨(R u93 Z1490 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2528 49),(R (R (R Z4507 u62 62) u91 91) u126 126)⟩,⟨⟨(R Z692 u16 16),(R (R Z5654 u91 91) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u39 Z1770 39),(R (R Z7409 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u120 Z2878 120),Z4816⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5093,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1114,Z6140,Z1114,Z1114⟩,⟨Z2048,(R (R Z7653 u44 44) u88 88),Z2048,Z2048⟩,Z3543⟩,⟨⟨Z353,(R Z5246 u127 127),Z353,Z353⟩,⟨Z1348,(R Z6480 u88 88),Z1348,Z1348⟩,(R u45 Z2302 45),Z3852⟩,⟨⟨Z517,(R (R Z5531 u91 91) u127 127),Z517,Z517⟩,⟨(R u93 Z1531 93),(R Z6894 u44 44),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2587 49),(R (R Z4668 u62 62) u126 126)⟩,⟨⟨(R Z771 u80 80),(R Z5710 u96 96),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1830,(R (R Z7435 u16 16) u80 80),Z1830,Z1830⟩,(R u124 Z2987 124),(R Z4850 u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5118,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z6224,Z1167,Z1167⟩,Z2145,Z3633⟩,⟨⟨Z380,(R (R Z5301 u62 62) u126 126),Z380,Z380⟩,⟨Z1382,(R Z6576 u44 44),Z1382,Z1382⟩,(R u109 Z2360 109),Z4052⟩,⟨⟨(R Z562 u91 91),(R (R Z5570 u62 62) u126 126),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R Z1627 u16 16),(R (R Z7078 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u120 Z2660 120),(R Z4739 u91 91)⟩,⟨⟨Z929,(R (R Z5759 u62 62) u126 126),Z929,Z929⟩,⟨Z1863,(R (R Z7457 u16 16) u80 80),Z1863,Z1863⟩,(R u124 Z3086 124),(R Z4910 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4925 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,(R (R Z5805 u62 62) u126 126),Z934,Z934⟩,⟨Z1869,(R (R Z7465 u16 16) u80 80),Z1869,Z1869⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z262,(R (R Z5127 u91 91) u96 96),Z262,Z262⟩,⟨Z1173,Z6264,Z1173,Z1173⟩,(R (R Z2162 u44 44) u46 46),Z3649⟩,⟨⟨(R Z402 u88 88),(R Z5420 u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1414,Z6596,Z1414,Z1414⟩,(R u45 (R u39 Z2384 39) 45),(R Z4148 u96 96)⟩,⟨⟨(R Z586 u16 16),(R (R Z5587 u91 91) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z7111 u44 44) u88 88),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u124 (R u120 Z2671 120) 124),(R (R Z4749 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4991 u91 91) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z997 20),Z5980,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1965,(R Z7501 u88 88),Z1965,Z1965⟩,Z3317⟩,⟨⟨Z290,Z5159,Z290,Z290⟩,⟨(R u20 Z1212 20),(R (R Z6328 u16 16) u80 80),(R u20 Z1212 20),(R u20 Z1212 20)⟩,Z2205,Z3733⟩,⟨⟨Z476,(R (R (R Z5452 u62 62) u91 91) u126 126),Z476,Z476⟩,⟨(R u29 Z1474 29),(R (R Z6733 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2506 113),Z4344⟩,⟨⟨(R Z614 u80 80),Z5618,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1749,(R (R Z7303 u16 16) u80 80),Z1749,Z1749⟩,Z2787,(R Z4783 u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5056 u62 62) u126 126) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),Z6072,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z2001 39),Z7580,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z3452⟩,⟨⟨Z329,(R (R Z5220 u62 62) u126 126),Z329,Z329⟩,⟨Z1328,Z6432,Z1328,Z1328⟩,Z2270,Z3774⟩,⟨⟨Z503,(R (R (R Z5501 u62 62) u112 112) u126 126),Z503,Z503⟩,⟨(R u93 Z1496 93),(R Z6806 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2553 113),(R Z4532 u96 96)⟩,⟨⟨(R Z718 u80 80),(R (R Z5671 u91 91) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1812 u103 103),(R (R Z7417 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u49 Z2907 49),Z4831⟩⟩,⟨⟨⟨Z178,(R Z5103 u91 91),Z178,Z178⟩,⟨(R Z1142 u88 88),Z6164,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2078 u103 103) u112 112),Z7689,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,Z3591⟩,⟨⟨Z360,(R (R Z5257 u91 91) u127 127),Z360,Z360⟩,⟨Z1355,(R Z6508 u44 44),Z1355,Z1355⟩,(R u109 Z2314 109),Z3880⟩,⟨⟨Z531,(R (R Z5537 u96 96) u112 112),Z531,Z531⟩,⟨(R u29 Z1555 29),(R (R Z6941 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2605 113),(R (R (R Z4702 u62 62) u112 112) u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5719 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1848,(R (R Z7444 u16 16) u80 80),Z1848,Z1848⟩,Z3011,(R (R Z4866 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4957,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z981,(R (R Z5841 u62 62) u126 126),Z981,Z981⟩,⟨(R u109 Z1906 109),(R (R (R Z7470 u16 16) u44 44) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z275,(R Z5132 u91 91),Z275,Z275⟩,⟨(R Z1195 u88 88),(R (R Z6296 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2177,Z3680⟩,⟨⟨(R u1 Z408 1),(R Z5430 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1419,Z6616,Z1419,Z1419⟩,(R u45 Z2395 45),(R (R Z4184 u62 62) u126 126)⟩,⟨⟨Z593,(R (R (R Z5596 u62 62) u91 91) u126 126),Z593,Z593⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7193 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2719 113),Z4755⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5003 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1001 20),Z5996,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1973,(R Z7508 u88 88),Z1973,Z1973⟩,Z3327⟩,⟨⟨Z294,(R (R Z5176 u62 62) u126 126),Z294,Z294⟩,⟨Z1254,(R (R Z6344 u16 16) u80 80),Z1254,Z1254⟩,(R Z2212 u44 44),Z3741⟩,⟨⟨Z488,(R Z5458 u96 96),Z488,Z488⟩,⟨(R u29 Z1480 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R u113 Z2513 113),(R Z4366 u127 127)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5632,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1756,(R (R (R Z7399 u16 16) u80 80) u88 88),Z1756,Z1756⟩,(R u120 Z2820 120),(R Z4802 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5062 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),Z6108,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z2032 39),(R Z7605 u44 44),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3463⟩,⟨⟨Z340,Z5225,Z340,Z340⟩,⟨Z1336,(R Z6452 u88 88),Z1336,Z1336⟩,Z2277,Z3811⟩,⟨⟨Z507,Z5512,Z507,Z507⟩,⟨Z1500,(R Z6832 u44 44),Z1500,Z1500⟩,(R u113 Z2557 113),(R (R Z4552 u96 96) u127 127)⟩,⟨⟨Z722,(R Z5687 u91 91),Z722,Z722⟩,⟨(R Z1817 u103 103),(R (R (R Z7426 u16 16) u80 80) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2942,(R Z4839 u91 91)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z5108,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1146,(R Z6188 u88 88),Z1146,Z1146⟩,⟨(R u109 Z2110 109),(R Z7734 u44 44),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3615⟩,⟨⟨Z369,(R (R (R Z5266 u62 62) u96 96) u126 126),Z369,Z369⟩,⟨Z1359,Z6536,Z1359,Z1359⟩,(R u109 Z2319 109),Z3884⟩,⟨⟨Z545,Z5544,Z545,Z545⟩,⟨(R u29 Z1565 29),(R Z7016 u44 44),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2615 113),(R (R (R Z4731 u62 62) u126 126) u127 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5736 u62 62) u96 96) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1855,(R (R Z7448 u16 16) u80 80),Z1855,Z1855⟩,(R u124 Z3028 124),(R (R Z4887 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4968 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z988 u91 91),(R (R (R Z5855 u62 62) u112 112) u126 126),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1937,(R (R Z7484 u16 16) u80 80),Z1937,Z1937⟩,(R u124 Z3102 124)⟩,⟨⟨Z282,(R Z5141 u96 96),Z282,Z282⟩,⟨(R Z1199 u88 88),(R (R (R Z6303 u16 16) u80 80) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2183,Z3699⟩,⟨⟨(R u65 Z446 65),Z5434,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1430 20),(R Z6636 u44 44),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u109 Z2421 109),(R (R Z4247 u62 62) u126 126)⟩,⟨⟨Z600,(R Z5601 u96 96),Z600,Z600⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7200 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2757 u56 56),Z4761⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5014,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1005 20),Z6012,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u39 Z1978 39),(R Z7532 u44 44),(R u39 Z1978 39),(R u39 Z1978 39)⟩,Z3359⟩,⟨⟨Z300,(R (R (R Z5192 u62 62) u126 126) u127 127),Z300,Z300⟩,⟨(R u93 Z1299 93),Z6392,(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2224,Z3760⟩,⟨⟨Z495,(R (R Z5471 u62 62) u126 126),Z495,Z495⟩,⟨(R u93 Z1486 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2523 49),(R (R Z4416 u62 62) u126 126)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5645 u62 62) u112 112) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1762,(R (R (R Z7404 u16 16) u44 44) u80 80),Z1762,Z1762⟩,(R u120 Z2872 120),Z4813⟩⟩,⟨⟨⟨(R u20 Z158 20),Z5089,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1107,Z6128,Z1107,Z1107⟩,⟨(R u39 Z2039 39),(R (R Z7636 u44 44) u88 88),(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z3512⟩,⟨⟨(R Z350 u103 103),Z5237,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1344,(R (R Z6468 u44 44) u88 88),Z1344,Z1344⟩,(R u124 Z2284 124),Z3843⟩,⟨⟨Z511,(R Z5525 u91 91),Z511,Z511⟩,⟨(R u29 Z1505 29),(R Z6863 u44 44),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2578 49),(R (R Z4616 u62 62) u126 126)⟩,⟨⟨(R Z747 u16 16),(R (R (R (R Z5700 u62 62) u91 91) u112 112) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1822,(R (R (R Z7431 u16 16) u80 80) u88 88),Z1822,Z1822⟩,(R u124 Z2975 124),(R (R (R Z4847 u62 62) u91 91) u126 126)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z5115 u91 91),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1155,(R Z6208 u44 44),Z1155,Z1155⟩,⟨(R u109 Z2122 109),(R Z7776 u44 44),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3619⟩,⟨⟨(R Z377 u16 16),(R (R Z5283 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1376,Z6552,Z1376,Z1376⟩,(R u109 Z2323 109),Z3990⟩,⟨⟨(R Z559 u91 91),(R (R Z5557 u62 62) u126 126),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1569 29),(R (R Z7073 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2628,Z4736⟩,⟨⟨(R u20 Z894 20),(R (R (R (R Z5745 u62 62) u96 96) u112 112) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1859,(R (R Z7453 u16 16) u80 80),Z1859,Z1859⟩,(R u128 (R u124 Z3083 124) 128),(R (R (R Z4903 u62 62) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4980 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z993 20),Z5964,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1948 u46 46),Z7492,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R Z3232 u64 64)⟩,⟨⟨Z286,Z5148,Z286,Z286⟩,⟨Z1204,(R (R Z6316 u16 16) u80 80),Z1204,Z1204⟩,Z2187,Z3716⟩,⟨⟨Z465,(R Z5442 u127 127),Z465,Z465⟩,⟨(R u29 Z1469 29),Z6664,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z4318⟩,⟨⟨Z607,(R (R Z5607 u96 96) u127 127),Z607,Z607⟩,⟨Z1729,(R (R Z7298 u16 16) u80 80),Z1729,Z1729⟩,(R u120 Z2772 120),Z4770⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5041 u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1009 20),Z6032,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u39 Z1989 39),Z7553,(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z3399⟩,⟨⟨(R u39 Z315 39),(R Z5211 u96 96),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1321,Z6416,Z1321,Z1321⟩,Z2238,Z3764⟩,⟨⟨Z499,Z5488,Z499,Z499⟩,⟨(R u93 Z1491 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2530 49),(R (R (R Z4508 u62 62) u91 91) u126 126)⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z5656 u91 91) u96 96),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1789,(R (R (R Z7411 u16 16) u80 80) u88 88),Z1789,Z1789⟩,(R u128 (R u120 Z2880 120) 128),Z4817⟩⟩,⟨⟨⟨Z163,Z5095,Z163,Z163⟩,⟨Z1127,(R Z6144 u44 44),Z1127,Z1127⟩,⟨(R u120 Z2068 120),(R (R Z7660 u44 44) u88 88),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3564⟩,⟨⟨Z354,(R (R Z5247 u91 91) u96 96),Z354,Z354⟩,⟨Z1350,(R Z6484 u88 88),Z1350,Z1350⟩,(R u45 Z2303 45),Z3861⟩,⟨⟨Z518,(R Z5532 u96 96),Z518,Z518⟩,⟨(R u93 Z1532 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2589 49),(R Z4672 u127 127)⟩,⟨⟨(R Z772 u80 80),(R (R Z5712 u96 96) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1831,(R (R Z7436 u16 16) u80 80),Z1831,Z1831⟩,(R u124 Z2988 124),(R Z4852 u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5120,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1169,(R (R Z6235 u16 16) u80 80),Z1169,Z1169⟩,Z2146,Z3637⟩,⟨⟨Z386,(R Z5302 u127 127),Z386,Z386⟩,⟨Z1383,Z6580,Z1383,Z1383⟩,(R u109 Z2362 109),(R Z4080 u96 96)⟩,⟨⟨(R Z563 u91 91),(R Z5571 u127 127),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R Z1628 u64 64),(R (R Z7080 u16 16) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u124 Z2662 124),(R Z4740 u96 96)⟩,⟨⟨(R Z930 u84 84),(R Z5760 u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1864,(R (R Z7459 u16 16) u80 80),Z1864,Z1864⟩,(R u124 Z3087 124),Z4911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4926 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R Z5806 u127 127),Z936,Z936⟩,⟨Z1870,(R (R Z7466 u16 16) u80 80),Z1870,Z1870⟩,(R u124 Z3092 124)⟩,⟨⟨Z263,(R Z5128 u91 91),Z263,Z263⟩,⟨Z1186,(R Z6268 u44 44),Z1186,Z1186⟩,Z2170,Z3672⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5422,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u20 Z1415 20),(R Z6604 u44 44),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u45 Z2385 45),Z4168⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z5589 u91 91),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1659,(R Z7145 u44 44),Z1659,Z1659⟩,(R u49 Z2682 49),(R Z4750 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4996 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z998 20),(R Z5984 u88 88),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1969,(R Z7503 u88 88),Z1969,Z1969⟩,Z3318⟩,⟨⟨Z291,(R (R Z5163 u62 62) u126 126),Z291,Z291⟩,⟨(R u20 Z1213 20),(R (R Z6332 u16 16) u80 80),(R u20 Z1213 20),(R u20 Z1213 20)⟩,Z2209,Z3735⟩,⟨⟨Z478,(R (R Z5453 u91 91) u127 127),Z478,Z478⟩,⟨(R u29 Z1475 29),(R Z6741 u44 44),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2507 113),Z4348⟩,⟨⟨Z615,Z5619,Z615,Z615⟩,⟨Z1750,(R (R Z7305 u16 16) u80 80),Z1750,Z1750⟩,(R u39 Z2801 39),Z4799⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5058,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),Z6080,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z2002 39),(R Z7581 u44 44),(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z3458⟩,⟨⟨Z331,(R Z5221 u127 127),Z331,Z331⟩,⟨Z1329,Z6436,Z1329,Z1329⟩,(R u124 Z2271 124),Z3793⟩,⟨⟨Z504,(R (R (R Z5508 u62 62) u126 126) u127 127),Z504,Z504⟩,⟨(R u93 Z1497 93),(R Z6811 u44 44),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2554 113),(R (R (R Z4546 u62 62) u96 96) u126 126)⟩,⟨⟨(R Z719 u80 80),(R Z5674 u91 91),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1813 u103 103),(R (R Z7421 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2927 113),(R (R Z4836 u62 62) u126 126)⟩⟩,⟨⟨⟨Z180,(R Z5104 u96 96),Z180,Z180⟩,⟨(R Z1143 u88 88),(R (R Z6176 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2083,(R Z7690 u44 44),Z2083,Z2083⟩,Z3596⟩,⟨⟨Z363,(R Z5259 u96 96),Z363,Z363⟩,⟨Z1356,Z6512,Z1356,Z1356⟩,(R u109 Z2315 109),Z3881⟩,⟨⟨Z539,(R (R (R Z5540 u62 62) u96 96) u126 126),Z539,Z539⟩,⟨(R u29 Z1556 29),(R (R Z6942 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2612 113),(R (R (R Z4703 u62 62) u112 112) u126 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5723 u62 62) u96 96) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1851,(R (R Z7445 u16 16) u80 80),Z1851,Z1851⟩,Z3018,(R Z4867 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4959,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z983 u84 84) u91 91),(R Z5842 u127 127),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R u109 Z1917 109),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z276,(R (R (R Z5136 u62 62) u91 91) u126 126),Z276,Z276⟩,⟨(R Z1196 u88 88),(R (R Z6298 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2179,Z3682⟩,⟨⟨(R u65 Z434 65),(R Z5431 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1424 20),Z6620,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u45 (R u39 Z2396 39) 45),Z4194⟩,⟨⟨Z594,(R (R Z5597 u91 91) u127 127),Z594,Z594⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7194 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2731,(R Z4756 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5010 u62 62) u96 96) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1002 20),Z6000,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1974,(R Z7510 u88 88),Z1974,Z1974⟩,Z3333⟩,⟨⟨Z295,(R Z5177 u127 127),Z295,Z295⟩,⟨(R u29 Z1255 29),(R Z6356 u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2217,Z3756⟩,⟨⟨Z489,(R (R (R Z5462 u62 62) u96 96) u126 126),Z489,Z489⟩,⟨(R u29 Z1483 29),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2516 113),(R Z4380 u96 96)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5637 u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1759,(R (R Z7400 u16 16) u80 80),Z1759,Z1759⟩,(R (R Z2839 u103 103) u127 127),Z4804⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5063,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1083 93),(R (R Z6109 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z2034 39),Z7606,(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z3465⟩,⟨⟨Z343,(R (R Z5233 u62 62) u126 126),Z343,Z343⟩,⟨Z1341,(R Z6456 u88 88),Z1341,Z1341⟩,(R u124 Z2278 124),Z3816⟩,⟨⟨Z508,(R (R Z5519 u62 62) u126 126),Z508,Z508⟩,⟨(R u29 Z1501 29),(R Z6841 u44 44),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2558 113),Z4556⟩,⟨⟨Z724,(R (R (R Z5691 u62 62) u91 91) u126 126),Z724,Z724⟩,⟨Z1818,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),Z1818,Z1818⟩,Z2946,(R Z4840 u91 91)⟩⟩,⟨⟨⟨Z189,Z5109,Z189,Z189⟩,⟨(R Z1147 u88 88),Z6192,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2115 109),(R Z7741 u44 44),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3616⟩,⟨⟨Z372,(R (R Z5267 u96 96) u127 127),Z372,Z372⟩,⟨Z1364,Z6540,Z1364,Z1364⟩,(R u109 Z2320 109),Z3885⟩,⟨⟨Z547,(R (R Z5549 u62 62) u126 126),Z547,Z547⟩,⟨(R u29 Z1566 29),(R Z7017 u44 44),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2616 113),(R (R (R Z4732 u62 62) u126 126) u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5737 u96 96) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1856,(R (R Z7449 u16 16) u80 80),Z1856,Z1856⟩,(R u124 Z3033 124),(R Z4888 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4969,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z990 20),(R (R (R Z5862 u62 62) u126 126) u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1943,(R (R Z7486 u16 16) u80 80),Z1943,Z1943⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z283,(R Z5142 u96 96),Z283,Z283⟩,⟨Z1200,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1200,Z1200⟩,Z2184,Z3706⟩,⟨⟨(R u65 Z447 65),Z5436,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1455 124),(R Z6644 u44 44),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R Z4248 u62 62) u126 126)⟩,⟨⟨Z601,(R Z5602 u96 96),Z601,Z601⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7203 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u120 Z2763 120),(R (R Z4766 u62 62) u126 126)⟩⟩,⟨⟨⟨Z88,(R (R Z5027 u62 62) u126 126),Z88,Z88⟩,⟨(R u20 Z1006 20),Z6016,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u39 Z1983 39),Z7533,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z3372⟩,⟨⟨Z308,Z5208,Z308,Z308⟩,⟨(R Z1304 u91 91),(R Z6404 u88 88),(R Z1304 u91 91),(R Z1304 u91 91)⟩,Z2235,Z3761⟩,⟨⟨Z496,Z5474,Z496,Z496⟩,⟨(R u93 Z1488 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2524 49),(R (R Z4464 u62 62) u126 126)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5652 u62 62) u126 126) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1763,(R (R Z7405 u16 16) u80 80),Z1763,Z1763⟩,(R u128 (R u120 Z2874 120) 128),(R Z4814 u91 91)⟩⟩,⟨⟨⟨Z159,(R Z5090 u91 91),Z159,Z159⟩,⟨Z1108,Z6132,Z1108,Z1108⟩,⟨Z2041,(R Z7637 u88 88),Z2041,Z2041⟩,Z3536⟩,⟨⟨(R Z351 u103 103),Z5238,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1345,(R Z6472 u88 88),Z1345,Z1345⟩,(R u124 Z2288 124),Z3847⟩,⟨⟨Z512,(R Z5526 u91 91),Z512,Z512⟩,⟨(R u29 Z1506 29),(R Z6866 u44 44),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2579 49),(R Z4620 u127 127)⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z5707 u62 62) u91 91) u126 126) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1824,(R (R (R Z7432 u16 16) u80 80) u88 88),Z1824,Z1824⟩,(R u124 Z2976 124),(R (R Z4848 u91 91) u127 127)⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z5116 u96 96),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1158,Z6212,Z1158,Z1158⟩,⟨(R u109 Z2128 109),(R Z7797 u44 44),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3620⟩,⟨⟨(R Z378 u16 16),(R Z5284 u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1380,Z6556,Z1380,Z1380⟩,(R u109 Z2325 109),(R (R Z4042 u62 62) u126 126)⟩,⟨⟨Z560,(R Z5558 u127 127),Z560,Z560⟩,⟨(R u93 Z1593 93),(R (R Z7074 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R Z2649 u56 56) u60 60),Z4737⟩,⟨⟨Z926,(R (R (R (R Z5752 u62 62) u96 96) u126 126) u127 127),Z926,Z926⟩,⟨Z1860,(R (R (R Z7454 u16 16) u44 44) u80 80),Z1860,Z1860⟩,(R u128 (R u124 Z3084 124) 128),Z4906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4981,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z994 20),Z5968,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1954,(R Z7494 u44 44),Z1954,Z1954⟩,(R Z3234 u64 64)⟩,⟨⟨Z287,Z5150,Z287,Z287⟩,⟨(R u20 Z1206 20),(R (R Z6320 u16 16) u80 80),(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2188,Z3718⟩,⟨⟨Z471,(R (R Z5443 u91 91) u96 96),Z471,Z471⟩,⟨(R u29 Z1471 29),Z6676,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z4322 u91 91)⟩,⟨⟨Z611,Z5608,Z611,Z611⟩,⟨Z1730,(R (R Z7299 u16 16) u80 80),Z1730,Z1730⟩,(R u120 Z2773 120),(R Z4773 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5045 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1010 20),Z6048,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u39 Z1993 39),(R Z7567 u88 88),(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z3417⟩,⟨⟨(R u39 Z318 39),Z5212,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1322,Z6420,Z1322,Z1322⟩,Z2239,Z3765⟩,⟨⟨Z500,(R (R Z5492 u62 62) u126 126),Z500,Z500⟩,⟨(R u93 Z1492 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2550 113),(R Z4516 u96 96)⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R (R Z5658 u91 91) u96 96) u112 112),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1799,(R (R Z7412 u16 16) u80 80),Z1799,Z1799⟩,(R u128 (R u120 Z2883 120) 128),(R (R Z4824 u62 62) u126 126)⟩⟩,⟨⟨⟨Z172,Z5096,Z172,Z172⟩,⟨Z1128,Z6148,Z1128,Z1128⟩,⟨Z2069,(R (R Z7667 u44 44) u88 88),Z2069,Z2069⟩,Z3572⟩,⟨⟨Z356,(R Z5248 u91 91),Z356,Z356⟩,⟨Z1351,Z6496,Z1351,Z1351⟩,(R u45 Z2306 45),Z3866⟩,⟨⟨Z519,(R Z5533 u96 96),Z519,Z519⟩,⟨(R u93 Z1534 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2602 113),(R (R Z4687 u62 62) u126 126)⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5715 u62 62) u96 96) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1834,(R (R (R Z7437 u16 16) u44 44) u80 80),Z1834,Z1834⟩,Z2992,(R (R (R Z4857 u62 62) u96 96) u126 126)⟩⟩,⟨⟨⟨Z244,Z5121,Z244,Z244⟩,⟨Z1170,(R (R Z6236 u16 16) u80 80),Z1170,Z1170⟩,Z2156,Z3639⟩,⟨⟨Z392,(R (R (R Z5305 u62 62) u112 112) u126 126),Z392,Z392⟩,⟨Z1384,Z6584,Z1384,Z1384⟩,(R u109 Z2364 109),(R (R Z4113 u62 62) u126 126)⟩,⟨⟨Z565,(R (R Z5575 u62 62) u126 126),Z565,Z565⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7088 u44 44),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u124 (R u120 Z2665 120) 124),Z4741⟩,⟨⟨(R Z931 u84 84),(R (R (R Z5781 u62 62) u112 112) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1865,(R (R (R Z7461 u16 16) u44 44) u80 80),Z1865,Z1865⟩,(R u124 Z3088 124),Z4912⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23095 ok23095)
